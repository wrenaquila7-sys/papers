"""Reproduce the interval and algebraic certificates in this source edition."""

import sys
from hashlib import sha256
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent.parent
FILES = {
    "main.tex": "e17f6648a2c8d516282cf662c8d16d6889f06e89c7d745268c732744eaa9c991",
    "anc/README.txt": "1ab5aacabf208f07df3f70130ef89180d81a89ac4764c5259632ffe3567f1604",
    "anc/algebra.py": "2d5d4ed0c6a247577ebe7dec5848d5ce7b7b8593ce878abe3205bb7ce8963ec4",
    "anc/cube.py": "212d14411caa4c29122f46cf5e6ec0cb667cf0a6f64209750a4b9d22c047349e",
    "anc/estimates.py": "dc9987dc2a270647904c88f269586a757753975027cbf88282878601122680ba",
    "anc/profiles.py": "70153be15b9608db766f1999c62f049afd63db44c47ab6f95e54635230a0eb8c",
    "anc/requirements.txt": "bb4f8aebda388ffdedfb18af388a182858b7b7e3da32432152feb80b654c63a3",
}
PROGRAMS = ("estimates.py", "algebra.py", "cube.py", "profiles.py")


def integrity():
    for name, expected in FILES.items():
        data = (ROOT / name).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise SystemExit("Source mismatch in " + name)
    print("PASS source edition", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    if len(sys.argv) != 1:
        raise SystemExit("Run the complete replay without arguments")
    integrity()
    for program in PROGRAMS:
        print("Running", program, flush=True)
        run_path(str(ROOT / "anc" / program), run_name="__main__")
    print("PASS complete", flush=True)


if __name__ == "__main__":
    main()
