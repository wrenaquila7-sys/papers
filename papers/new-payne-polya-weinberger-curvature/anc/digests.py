"""Recompute the SHA-256 digest table of replay.py.  Not part of the replay.

    python3 anc/digests.py          print the table for the current files
    python3 anc/digests.py --write  rewrite the table in anc/replay.py in place

The table covers main.tex and every file in anc/ except replay.py itself.  Run it after any
change to the manuscript or to the programs, then rerun the replay.
"""

import sys
from hashlib import sha256
from pathlib import Path

ANC = Path(__file__).resolve().parent
ROOT = ANC.parent
BEGIN = "# BEGIN DIGESTS (written by anc/digests.py)\n"
END = "# END DIGESTS\n"


def table():
    names = ["main.tex"] + sorted(
        "anc/" + p.name for p in ANC.iterdir()
        if p.is_file() and p.name != "replay.py" and not p.name.endswith(".pyc"))
    lines = ["FILES = {\n"]
    for name in names:
        lines.append('    "%s": "%s",\n' % (name, sha256((ROOT / name).read_bytes()).hexdigest()))
    lines.append("}\n")
    return "".join(lines)


def main():
    t = table()
    if sys.argv[1:] == ["--write"]:
        path = ANC / "replay.py"
        src = path.read_text(encoding="ascii")
        i, j = src.index(BEGIN) + len(BEGIN), src.index(END)
        path.write_bytes((src[:i] + t + src[j:]).encode("ascii"))
        print("digest table written to anc/replay.py")
    elif sys.argv[1:]:
        raise SystemExit(__doc__)
    sys.stdout.write(t)


if __name__ == "__main__":
    main()
