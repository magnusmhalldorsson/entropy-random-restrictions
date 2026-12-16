"""Compile the Proposition 8 modules and replay the stated targets from scratch."""
from pathlib import Path
import os
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MAIN = HERE.parents[1] / "lean"
MODULES = ["SIBase", "SIUpper", "SITilt", "SIChi", "SIReveal", "SIChain",
           "SIRatio", "SICharge", "SIMoment", "SIClipping", "SIEnd", "SIApply"]
TARGETS = ["clipping", "upper_mgf", "spectral_mgf", "uniform_of_mgf",
           "proposition_eight", "amplify_to_EI", "retention", "tensorisation"]


def check(project):
    def run(*args, capture=False, env=None):
        return subprocess.run(args, cwd=project, env=env, check=True, text=True,
                              stdout=subprocess.PIPE if capture else None).stdout
    run("lean", "--version")
    run("lake", "build", "Independent", "Master")
    # Load the adaptation of the Lean 4.24 replay code used for the main project.
    checker = runpy.run_path(str(project / "verify.py"))["checker_source"]
    prefix = Path(run("lean", "--print-prefix", capture=True).strip())
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        for name in MODULES:
            run("lake", "env", "lean", "-R", str(HERE),
                "-o", str(Path(temp) / (name + ".olean")),
                str(HERE / (name + ".lean")), env=env)
        names = ["SpectralEntropy." + name for name in TARGETS]
        report = Path(temp) / "Status.lean"
        report.write_text("import SIApply\n" + "".join("#print axioms " + name + "\n" for name in names))
        lines = run("lake", "env", "lean", str(report), env=env, capture=True).splitlines()
        for name in names:
            if not any(line == f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                       for line in lines):
                raise RuntimeError(lines)
        print("Checked axiom reports for all eight targets", flush=True)
        replay = Path(temp) / "Replay.lean"
        replay.write_text(checker(prefix).replace("module := `GeneralFramework", "module := `SIApply"))
        run("lake", "env", "lean", "--run", str(replay), *names, env=env)


if __name__ == "__main__":
    check(MAIN)
