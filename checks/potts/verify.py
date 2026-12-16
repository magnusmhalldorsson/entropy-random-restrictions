"""Check the weighted Potts theorem, its four model estimates and the conditional criterion."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
EXTERNAL = HERE.parent / "projection"
projection = runpy.run_path(str(EXTERNAL / "verify.py"))
run = projection["run"]


def sources(tmp):
    """Collect the exact local imports, with checked line edits for Lean 4.33.1."""
    folders = (HERE, EXTERNAL, HERE.parent / "spectral-entropy", HERE.parents[1] / "lean")
    edits = json.loads((HERE / "compat.json").read_text())
    deps = {}

    def visit(name):
        if name in deps:
            return
        if not re.fullmatch(r"[A-Za-z0-9_]+", name):
            raise ValueError(name)
        filename = name + ".lean"
        src, = [d / filename for d in folders if (d / filename).exists()]
        lines = src.read_text().splitlines()
        for number, old, new in reversed(edits.pop(name, [])):
            if lines[number - 1] != old:
                raise ValueError(f"Unexpected source at {name}:{number}")
            lines[number - 1:number] = [] if new is None else [new]
        text = "\n".join(lines) + "\n"
        (tmp / filename).write_text(text)
        deps[name] = {m for m in re.findall(r"^import (\S+)", text, re.M)
                      if not m.startswith(("Optimal.", "Mathlib."))}
        for dep in deps[name]:
            visit(dep)

    visit("PottsTheorem")
    if edits:
        raise ValueError(f"Unused edits for {list(edits)}")
    return deps


def build(tmp, lean, env, jobs):
    deps = sources(tmp)
    pending, done, active = set(deps), set(), {}
    with ThreadPoolExecutor(jobs) as pool:
        while pending or active:
            for name in sorted(pending):
                if deps[name] <= done:
                    task = pool.submit(run, tmp, lean, "-o", name + ".olean",
                                       name + ".lean", env=env)
                    active[task] = name
                    pending.remove(name)
            if not active:
                raise ValueError(f"Import cycle at {pending}")
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                task.result()
                name = active.pop(task)
                done.add(name)
                print(f"[{len(done)}/{len(deps)}] {name}", flush=True)
    checker = (EXTERNAL / "Replay.lean").read_text().split("def main : IO Unit := do")[0]
    (tmp / "Replay.lean").write_text(checker + """def main : IO Unit := do
  initSearchPath (← findSysroot)
  verify `PottsTheorem `WeightedPotts.Model.corollary_nine
  verify `PottsInputs `WeightedPotts.Model.corollary_five_inputs
  verify `PottsEntropy `WeightedPotts.Model.tensorisation_of_tests
""")
    run(tmp, lean, "-s", "65536", "--run", "Replay.lean", env=env)


def verify(root, jobs):
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("ELAN_TOOLCHAIN", None)
    project = projection["prepare"](root)
    lean = Path(run(project, "lean", "--print-prefix", capture=True).strip()) / "bin/lean"
    paths = run(project, "lake", "env", "printenv", "LEAN_PATH", capture=True).strip()
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + paths,
                   PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
        env.setdefault("LEAN_NUM_THREADS", "3")
        build(Path(tmp), lean, env, jobs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="reuse a dedicated upstream checkout")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if args.checkout:
        verify(args.checkout.resolve(), args.jobs)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp), args.jobs)
