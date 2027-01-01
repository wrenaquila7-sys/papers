#!/usr/bin/env python3
"""Optional replay of the original mixed trees for Light, Proposition A.1(2).
The reconstructed C++ file is © 2026 Lan Light under MIT. See SOURCES.md.
"""
from pathlib import Path
import hashlib
import os
import subprocess
import tempfile
import time

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE")
os.chdir(Path(__file__).resolve().parent)


def source():
    # Undo exactly the three changes made for partial.cpp.
    text = Path("partial.cpp").read_text()
    text = text.replace("gammaB=frac(66,1000), loss=frac(33,100), tau=frac(736,1000)",
                        "gammaB=frac(63,1000), loss=frac(8,25), tau=frac(743,1000)")
    text = text.replace("frac(8,25)*(", "loss*(")
    text = text.replace('''    Tree("M-1",-1,-18100);
    Tree("M2",2,-18100);''', '''    Tree("X",-2,-19300);
    Tree("X-noA",-2,30000,true);
    Tree("M-1",-1,20000);
    Tree("M0",0,6000);
    Tree("M1",1,5000);
    Tree("M2",2,20000);
    Tree("M3",3,20000);
    Tree("M4",4,20000);
    Tree("M5",5,20000);''')
    data = text.encode()
    expected = "ff8917d85af0f011d85aaec009c54965f4ac71d4feb2f03b69309911ae89e0b5"
    assert hashlib.sha256(data).hexdigest() == expected
    return data


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="upstream-", dir=Path.cwd()) as work:
        code = Path(work) / "mixed.cpp"
        exe = Path(work) / "mixed"
        code.write_bytes(source())
        print("Lan Light v1.0.1 mixed.cpp digest matches", flush=True)
        subprocess.run(["g++", "-std=c++20", "-O3", "-UNDEBUG", "-DBITS=40",
                        "-fno-fast-math", "-ffp-contract=off",
                        "-fsanitize=undefined,float-cast-overflow",
                        "-fsanitize-undefined-trap-on-error", code, "-o", exe],
                       check=True)
        output = subprocess.check_output([exe], text=True)
        print(output, end="")
        lines = output.splitlines()
        assert lines[-1] == "MIXED PASS"
        assert [line.split()[0] for line in lines[:-1]] == (
            "diagonal single X X-noA M-1 M0 M1 M2 M3 M4 M5".split())
        counts = [int(line.split()[1]) for line in lines[:-1]]
        assert counts == [2699, 672495, 17301, 24757, 29761, 1987857, 1591711,
                          797795, 801103, 3235263, 1496631]
        print("UPSTREAM PASS (nine unpriced trees,", sum(counts[2:]), "nodes)")
    print("Elapsed %.1f seconds" % (time.monotonic() - start))
