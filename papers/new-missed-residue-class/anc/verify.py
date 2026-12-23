#!/usr/bin/env python3
"""Runs missed.py again and compares its output with the stored file missed.log.

Usage:  python3 verify.py

The program prints one line PASS or FAIL for each test and ends with the exit status 0 only if every test passes.
"""
import os
import subprocess
import sys

OK = True


def check(text, cond):
    global OK
    print("%s  %s" % ("PASS" if cond else "FAIL", text))
    if not cond:
        OK = False


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    log = os.path.join(here, "missed.log")
    present = os.path.isfile(log)
    check("the stored file missed.log exists", present)
    stored = ""
    if present:
        with open(log) as f:
            stored = f.read()
    run = subprocess.run([sys.executable, "-B", os.path.join(here, "missed.py")], cwd=here,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    check("missed.py ends with the exit status 0", run.returncode == 0)
    check("missed.py writes nothing to the error stream", run.stderr == "")
    check("the output of missed.py equals missed.log", stored != "" and run.stdout == stored)
    lines = stored.splitlines()
    marked = [line for line in lines if line.startswith("CHECK")]
    check("missed.log has %d lines that begin with CHECK, and each of them ends with yes" % len(marked),
          len(marked) > 0 and all(line.endswith(": yes") for line in marked))
    check("the last line of missed.log is ALL CHECKS PASSED with this number of checks",
          len(lines) > 0 and lines[-1] == "ALL CHECKS PASSED (%d checks)" % len(marked))
    for part in range(1, 6):
        check("missed.log contains part %d" % part, any(line.startswith("PART %d." % part) for line in lines))
    print("ALL TESTS PASSED" if OK else "SOME TESTS FAILED")
    sys.exit(0 if OK else 1)


if __name__ == "__main__":
    main()
