"""Run with python3 -I -B anc/replay.py from the source directory."""

from pathlib import Path
from runpy import run_path


def main():
    directory = Path(__file__).resolve().parent
    for name in ("small.py", "coefficients.py", "bounds.py", "estimate.py"):
        run_path(str(directory / name), run_name="__main__")


if __name__ == "__main__":
    main()
