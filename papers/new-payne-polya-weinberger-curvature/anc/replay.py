"""Reproduce the numerical illustrations of this source edition (remark rem:numerics of main.tex)."""

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import sys
import time
from hashlib import sha256
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent.parent
# BEGIN DIGESTS (written by anc/digests.py)
FILES = {
    "main.tex": "3d3b6c591cb9ae3819843c6f0fce098cc7414c4c4d52ff936aef0c51ff5b349a",
    "anc/README.txt": "4588636eca8887c629d42a3650e31f6aa94600eceb81a592ab61d7d1fafeab52",
    "anc/bessel.py": "867af621b022ab34e0f6cba4e77ccea03709483a1034245596525bde658259d4",
    "anc/caps.py": "e0651f04d69fec889b3b09c677bfc9a404d45e565cc21ef9025a5fd923845029",
    "anc/digests.py": "ee349f010c9a9fbee868eef4efbead654b364addb1d9dedd2ec98333b0577bdd",
    "anc/holes.py": "b2893e706633bb47399ebfcb3ec188ebad5a78d4899ad9ccbfb4b05d4368a79f",
    "anc/latitude.py": "8e71257a1b51e4325a2d47e17de91b39e114494d0f75f282131a1336b9d8cd07",
    "anc/model.py": "4f5517a2cb4ac8a82addb179a66ece2b2b3529eac97d6e0ac7af8f654fd8e967",
    "anc/requirements.txt": "528a10a63bbc1a3543dbe299e9d3b9c1955883528db36f55f5ddf157802e1616",
}
# END DIGESTS
PROGRAMS = ("model.py", "bessel.py", "caps.py", "holes.py", "latitude.py")


def integrity():
    if not FILES:
        raise SystemExit("Empty digest table: run anc/digests.py --write")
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
    t0 = time.time()
    for program in PROGRAMS:
        print("Running", program, flush=True)
        run_path(str(ROOT / "anc" / program), run_name="__main__")
    print("PASS complete (%.0f s)" % (time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
