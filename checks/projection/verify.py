"""Build the pinned upstream target and replay its proof in a fresh Lean kernel."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ORIGIN = "https://github.com/KeShih/proper-coloring-rapid-mixing.git"
REV = "1d16bbff8e1a0b9b97e504be4b5ae4b12831b494"
TARGET = "Optimal/Field/Projected.lean"
SHA = "a3691b6bad94b4d1fb224427c59f54b9793749bb6294e03e2621e63e0a460fe1"


def run(path, *args, capture=False, env=None):
    return subprocess.run(args, cwd=path, check=True, text=True, env=env,
                          stdout=subprocess.PIPE if capture else None).stdout


def checkout(path, url, rev):
    path.mkdir(parents=True, exist_ok=True)
    if not (path / ".git").is_dir():
        if any(path.iterdir()):
            raise ValueError(f"Expected empty directory at {path}")
        run(path, "git", "init", "-q")
        run(path, "git", "remote", "add", "origin", url)
        run(path, "git", "fetch", "--depth=1", "origin", rev)
        run(path, "git", "checkout", "-q", "--detach", rev)
    if run(path, "git", "rev-parse", "HEAD", capture=True).strip() != rev:
        raise ValueError(f"Incorrect revision at {path}")
    if run(path, "git", "status", "--porcelain", capture=True):
        raise ValueError(f"Unclean source tree at {path}")


def prepare(root):
    checkout(root, ORIGIN, REV)
    project = root / "optimal-coloring"
    if sha256((project / TARGET).read_bytes()).hexdigest() != SHA:
        raise ValueError("Unexpected projection source")
    packages = json.loads((project / "lake-manifest.json").read_text())["packages"]
    for item in packages:
        if item["type"] == "git":
            checkout(project / ".lake/packages" / item["name"], item["url"], item["rev"])
    run(project, "lake", "exe", "cache", "get")
    run(project, "lake", "build", "Optimal.Field.Projected")
    checkout(root, ORIGIN, REV)
    print(f"Upstream {REV}\n{TARGET} SHA-256 {SHA}", flush=True)
    run(project, "lean", "--version")
    return project


def verify(root):
    project = prepare(root)
    # Build the three local modules outside the pinned source tree. Start
    # each run with an empty directory, even when reusing the upstream build.
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module in ("Check", "Reduction", "Pinning"):
            run(project, "lake", "env", "lean", "-R", str(HERE),
                "-o", str(Path(tmp) / (module + ".olean")),
                str(HERE / (module + ".lean")), env=env)
        run(project, "lake", "env", "lean", "-s", "65536", "--run",
            str(HERE / "Replay.lean"), env=env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="keep or reuse a dedicated checkout")
    args = parser.parse_args()
    if args.checkout:
        verify(args.checkout.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            verify(Path(tmp))
