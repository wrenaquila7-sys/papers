"""Keep an explicit #print axioms for every named theorem of the modules."""
import re
import sys
from pathlib import Path

mode, *modules = sys.argv[1:]
headers = ["import Counts", "import Passes", "", "-- All named theorems, in build order."]
names = []
for module in modules:
    namespaces = []
    headers.append(f"\n-- {module}.lean")
    for line in Path(f"{module}.lean").read_text().splitlines():
        entry = re.match(r"^(namespace|end|theorem|lemma)\s+(\S+)", line)
        if entry is None:
            continue
        keyword, name = entry.groups()
        if keyword == "namespace":
            namespaces.append(name)
        elif keyword == "end":
            if namespaces.pop() != name:
                raise SystemExit(f"Unbalanced namespace in {module}")
        else:
            full = ".".join([*namespaces, name])
            names.append(full)
            headers.append("#print axioms " + full)
    if namespaces:
        raise SystemExit(f"Open namespace in {module}")
source = "\n".join(headers) + "\n"
if mode == "write":
    Path("Audit.lean").write_text(source)
    raise SystemExit(0)
if source != Path("Audit.lean").read_text():
    raise SystemExit("Audit.lean does not match the source declarations")
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = []
for line in Path(".build/audit.txt").read_text().splitlines():
    result = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if result is None:
        raise SystemExit(f"Unexpected audit text {line!r}")
    seen.append(result[1])
    axioms = set(result[2].split(", ")) if result[2] else set()
    if not axioms <= allowed:
        raise SystemExit(f"Unexpected axiom in {line}")
if names != seen:
    raise SystemExit("Audit output and theorem names disagree")
print(f"Verified {len(seen)} theorem reports. Only standard axioms occurred.")
