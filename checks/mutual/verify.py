"""Build the mutual-preferences extension and replay its proofs in Lean 4.24."""
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MAIN = HERE.parents[1] / "lean"
MODULES = ["RewardScale", "RewardInfluence", "RewardRows", "RewardTests",
           "RewardBound", "RewardRange", "RewardOrders", "RewardEvent",
           "RewardLower", "RewardAsymptotics", "RewardSharp", "RewardThreshold",
           "RewardFinite", "RewardComplete"]
TARGETS = ["upper", "tensorisation", "mixing", "two_orders", "lower",
           "sharp", "power_limit", "threshold", "attained", "bounded_iff"]


def verify():
    def run(*args, capture=False, env=None):
        return subprocess.run(args, cwd=MAIN, env=env, check=True, text=True,
                              stdout=subprocess.PIPE if capture else None).stdout

    run("lake", "build", "PinnedClique", "CliqueSeparation", "FullSupport")
    prefix = Path(run("lean", "--print-prefix", capture=True).strip())
    checker = runpy.run_path(str(MAIN / "verify.py"))["checker_source"]
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        for module in MODULES:
            run("lake", "env", "lean", "-R", str(HERE), "-o",
                str(Path(temp) / (module + ".olean")), str(HERE / (module + ".lean")), env=env)
        names = ["Clique.Range." + name for name in TARGETS]
        script = Path(temp) / "AuditReward.lean"
        script.write_text("import " + MODULES[-1] + "\n" +
                          "".join("#print axioms " + name + "\n" for name in names))
        lines = run("lake", "env", "lean", str(script), env=env, capture=True).splitlines()
        for name in names:
            line = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if line not in lines:
                raise RuntimeError(lines)
            print(line, flush=True)
        script.write_text(checker(prefix).replace("module := `GeneralFramework",
                                                 "module := `" + MODULES[-1]))
        lines = run("lake", "env", "lean", "--run", str(script), *names,
                    env=env, capture=True).splitlines()
        if lines[1:] != ["Replayed " + name for name in names]:
            raise RuntimeError(lines)
        print(*lines, sep="\n")


if __name__ == "__main__":
    verify()
