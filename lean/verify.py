"""Check all 557 reported declarations of the Lean 4.24 project."""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, capture=False):
    return subprocess.run(args, cwd=HERE, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def checker_source(prefix):
    # The 4.24 frontend's async declaration table normalises private names
    # across modules. Use the checked kernel API directly to retain full names.
    # A single quotDecl installs all four quotient primitives together.
    src = (prefix / "src/lean/Lean/Replay.lean").read_text()
    preamble = src[:src.index("\nmodule\n")]
    body = src.split("namespace Lean.Environment\n", 1)[1]
    src = preamble + "\nimport Lean\nopen Lean\nnamespace Audit\n" + body
    for old, new in [
        ("env : Environment", "env : Kernel.Environment"),
        ("IO Environment := do", "IO Kernel.Environment := do"),
        ("addDecl (Declaration.quotDecl)",
         "unless ((← get).env.find? name).isSome do\n          addDecl (Declaration.quotDecl)"),
    ]:
        if old not in src:
            raise ValueError("Unexpected Lean replay source. Check the pinned toolchain.")
        src = src.replace(old, new)
    src += """

end Audit
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `GeneralFramework}] {}
  let result ← Audit.replay e.constants.map₁ (← mkEmptyEnvironment 0).toKernelEnv
  for n in args do
    unless (result.find? n.toName).isSome do throw <| IO.userError s!"Missing {n}"
    IO.println s!"Replayed {n}"
"""
    # Lean recursively checks the actual dependencies of each target.
    # Initialise equality first for the kernel's quotient primitives.
    src = src.replace("def replay (newConstants", "def replay (roots : List Name) (newConstants")
    src = src.replace("      for n in remaining do",
                      "      replayConstant ``Eq\n      for n in roots do")
    src = src.replace("Audit.replay e.constants", "Audit.replay (args.map String.toName) e.constants")
    src = src.replace("  return s.env",
                      '  IO.println s!"Checked {remaining.size - s.remaining.size} dependencies"\n  return s.env')
    return src


def main():
    run("lean", "--version")
    run("lake", "build")
    rows = run("lake", "env", "lean", "GeneralFramework.lean", capture=True).splitlines()
    if len(rows) != 557 or rows != (HERE / "AXIOMS.txt").read_text().splitlines():
        raise ValueError("Unexpected axiom report")
    names = []
    for row in rows:
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", row)
        if not match or match[1] in names or (match[2] and set(match[2].split(", ")) - ALLOWED):
            raise ValueError(row)
        names.append(match[1])
    print(f"Matched {len(names)} axiom reports", flush=True)
    prefix = Path(run("lean", "--print-prefix", capture=True).strip())
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "ReplayTargets.lean"
        source.write_text(checker_source(prefix))
        lines = run("lake", "env", "lean", "--run", str(source), *names, capture=True).splitlines()
        if not lines or not re.fullmatch(r"Checked [0-9]+ dependencies", lines[0]):
            raise ValueError(lines[:3])
        if lines[1:] != ["Replayed " + t for t in names]:
            raise ValueError("Incomplete kernel replay")
        print(lines[0])
        print(f"PASS: replayed all {len(names)} reported targets")


if __name__ == "__main__":
    main()
