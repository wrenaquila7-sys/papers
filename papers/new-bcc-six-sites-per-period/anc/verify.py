"""Replay the proof in independent temporary trees. Run with Python assertions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
GROUP = {
    "base": ["base.py all --sizes"],
    "local": ["six/replay", "independent/replay", "independent/five",
              "lone/replay", "qfive/replay", "high.py", "simplex/replay"],
    "low": ["sections/low"],
    "spanning": ["sections/weaker"],
    "polygons": ["sections/" + p for p in ("sweep/replay", "seven/replay",
        "columns/replay", "more/replay", "twelve", "bands")],
    "rows": ["sections/layers/replay", "sections/three/replay", "sections/three/more"],
    "density": ["chambers/" + p for p in ("refs/check", "wedge.py", "rates.py",
        "shared.py", "short.py", "vertical.py", "combine.py", "seven.py", "surface_stats.py",
        "outside.py", "byphase")],
    "fans": ["chambers/" + p for p in ("five", "sixband5", "many", "rims",
        "disks", "annuli", "puncture")],
    "seven": ["chambers/sevenstrip/replay"]
}

def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    groups = sys.argv[1:] or ["all"]
    if groups == ["all"]:
        groups = list(GROUP)
    if any(x not in GROUP for x in groups):
        raise SystemExit("Choose all, or any of " + " ".join(GROUP))
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + env["PATH"]
    for key in ("PYTHONDONTWRITEBYTECODE", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
                "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        env[key] = "1"
    for group in groups:
        with TemporaryDirectory(prefix="cover-") as tmp:
            root = Path(tmp).resolve() / "anc"
            shutil.copytree(HERE, root, ignore=shutil.ignore_patterns("__pycache__", "cover-*"))
            env["TMPDIR"] = str(root)
            for command in GROUP[group]:
                name, *args = command.split()
                program = root / name
                run = [str(program), *args]
                if name.endswith(".py"):
                    run[:0] = [sys.executable, "-B"]
                print("BEGIN", group, command, flush=True)
                subprocess.run(run, env=env, cwd=program.parent, check=True)
                print("PASS", group, command, flush=True)
    print("PASS", " ".join(groups), flush=True)

if __name__ == "__main__":
    main()
