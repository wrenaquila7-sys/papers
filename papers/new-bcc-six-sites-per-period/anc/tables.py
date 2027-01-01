"""Collect the main enumeration counts from the standard output of verify.py."""
import sys
from verify import GROUP


def add(columns):
    return tuple(sum(map(int, col)) for col in zip(*columns, strict=True))


def report(cmd, lines):
    def fields(prefix):
        return [r.split() for r in lines if r.startswith(prefix)]

    if cmd.startswith("base.py"):
        assert "Verification PASS all" in lines
        for r in lines:
            if r.startswith(("Five colours,", "PASS 8963", "Six-site totals", "Expected failure")):
                print(r)
    elif cmd == "six/replay":
        assert lines[-1] == "PASS"
        print("Pyramid", *lines[-3].split()[:-1])
        print(lines[-2].strip())
    elif cmd in ("independent/replay", "independent/five", "lone/replay", "qfive/replay"):
        assert lines[-1] == "PASS"
        for r in fields("counts "):
            print(*r)
        for r in fields("done "):
            print(*r[:-1])
    elif cmd == "high.py":
        t = [s for s in lines if "before and after" in s]
        assert [int(s.split()[0]) for s in t] == [54,53,52,51,50]
        assert all("incidences [(0, 0)," in s for s in t)
        assert lines[-1] == "PASS"
        print("Upper sizes 54 through 50")
    elif cmd == "simplex/replay":
        c = fields("case ")
        assert len(c) == 23 and lines[-1] == "PASS"
        print("One four-block", *c[-1][3:-1])
    elif cmd in ("sections/low", "sections/weaker"):
        t = [list(map(int, r[1:-1])) for r in fields("done ")]
        assert all(r[4] == 0 and r[3] == r[5] + r[6] for r in t)
        if cmd.endswith("/low"):
            assert "control deletion detected" in lines
            assert [r[0] for r in t] == [12438]
            print(*fields("vectors ")[0])
        else:
            assert [r[0] for r in t] == [1296718,419,2613,8574,17442,25669,28875,
                                         24869,17000,8238,3230,1139,430]
            print("Ordinary", *add(t[1:]))
        print("Paired", *t[0])
    elif cmd == "sections/sweep/replay":
        t = [list(map(int, r.split()[2:7:2])) for r in lines if " total " in r]
        assert t == [[2,2,0],[20,4,0],[4460,0,0],[20982250,0,0]]
        for n, r in enumerate(t, 3):
            print(n, *r)
    elif cmd == "sections/layers/replay":
        t = [r.split() for r in lines if r and r[0].isdigit()]
        assert len(t) == 20 and all(r[1] == "1" for r in t)
        print("Boxes", sum(int(r[2]) for r in t))
    elif cmd.startswith("sections/three/"):
        t = fields("total ")
        assert len(t) == 52
        totals = add(r[1:r.index("probes")] for r in t)
        print("Totals", *totals)
        if cmd.endswith("replay"):
            t = fields("combs ")
            assert len(t) == 52
            print("Assignments", *add(r[1:] for r in t))
        else:
            # Field 11 on each producer total is counter 9 after the tag.
            assert len(totals) == 12 and all(r[10].isdecimal() for r in t)
            [selected] = fields("selected ")
            [consumer] = fields("consumed ")
            assert len(selected) == 2 and selected[1].isdecimal()
            assert len(consumer) == 4 and consumer[2] == "comparisons"
            assert consumer[1].isdecimal() and consumer[3].isdecimal()
            assert totals[9] == int(selected[1]) == int(consumer[1]) == 49826
            assert int(consumer[3]) == 1595306
            assert lines.count("PASS damaged row 2 rejected") == 1
            print(*selected)
            print(*consumer)
            print("PASS damaged row 2 rejected")
    elif cmd == "chambers/refs/check":
        t = [r for r in lines if r.endswith("passes True")]
        assert len(t) == 2
        for r in t:
            print(r)
    elif cmd in ("chambers/combine.py", "chambers/seven.py"):
        start, off = (1810, 2) if cmd.endswith("combine.py") else (1770, 1)
        t = [tuple(map(int, r[off:off+2])) for r in fields("forest ")]
        assert t == [(i, i+2) for i in range(start, 1888, 2)]
        print("Height intervals", len(t), start, 1888)
    elif cmd == "chambers/outside.py":
        assert len(fields("boundary ")) == 15
        assert lines[-1] == "PASS every exterior identification 119 2285"
        print(lines[-1])
    elif cmd == "chambers/byphase":
        pos = [63500]*2
        for r in lines:
            a, b, *_, mode, good, seconds = r.split()
            assert pos[int(mode)] == int(a) < int(b) and good == "1"
            pos[int(mode)] = int(b)
        assert pos == [94400]*2
        print("Phase rows", len(lines))
    elif cmd == "chambers/five":
        assert lines[-1] == "PASS"
        print("Graphs", fields("30 | ")[-1][2])
    elif cmd == "chambers/sixband5":
        assert lines.count("failed 0") == 2
        t = [r.split() for r in lines if r and r[0].isdigit()]
        assert [int(r[0]) for r in t] == list(range(1,23))*2
        assert all(r[-2] == "0" for r in t)
        print("Rim cases", sum(int(r[2]) for r in t))
    elif cmd == "chambers/many":
        t = fields("parameters ")
        assert ["".join(r[1:4]) for r in t] == ["730","831","932","820"]
        for r in t:
            print(*r)
    elif cmd == "chambers/rims":
        t = fields("walls ")
        assert [r[1] for r in t] == ["13","12","11","10","9","9","9"]
        rows = [r.split() for r in lines if r and r[0].isdigit()]
        rows = [r for r in rows if len(r) == 14]
        assert rows and all(r[-2] == "0" for r in rows)
        print("Wall ranges", len(t))
    elif cmd in ("chambers/disks", "chambers/annuli"):
        disk = cmd.endswith("disks")
        count = [4,5,37,93,10,81,365,738,952] if disk else [6,16,2,2,24,69]
        groups = []
        for s in lines:
            if s.startswith("Interior " if disk else "Boundary "):
                groups.append([])
            elif s and s[0].isdigit():
                a = list(map(int, s.split()[:-1]))
                assert len(a) == 19 and a[0] == a[1] == len(groups[-1])+1
                assert a[11 if disk else 10] == a[15] == 0
                groups[-1].append(a)
        assert list(map(len, groups)) == count
        for group in groups:
            print(*(group[-1][i] for i in (1,2,9,12,15)))
        print("Patterns", sum(count), "wall choices", sum(g[-1][2] for g in groups))
    elif cmd == "chambers/puncture":
        t = [r.split() for r in lines if r and r[0].isdigit()]
        assert [r[0] for r in t] == ["1","2","3"]*5 and all(r[8] == "0" for r in t)
        print("Allocations", *(r[2] for r in t[2::3]))
    elif cmd == "chambers/sevenstrip/replay":
        t = [r for r in lines if r.endswith("strict True")]
        assert [int(r.split()[1]) for r in t] == [45,45,48]
        assert "PASS negative control" in lines
        assert len(fields("Unsettled double ")) == 1
        assert len(fields("PASS 4")) == 2
        for s in t + [r for r in lines if r.startswith("PASS ")]:
            print(s)


def extract(stream):
    source = iter(line.rstrip() for line in stream)
    groups = []
    for s in source:
        if s == "PASS " + " ".join(groups):
            if not groups or any(source):
                raise ValueError("Invalid completion line")
            print(s)
            return
        _, key, cmd = s.split(" ", 2)
        if key not in GROUP or cmd != GROUP[key][0]:
            raise ValueError(s)
        groups.append(key)
        for j, cmd in enumerate(GROUP[key]):
            label = key + " " + cmd
            if (s if j == 0 else next(source)) != "BEGIN " + label:
                raise ValueError("Missing " + label)
            rows = []
            for r in source:
                if r == "PASS " + label:
                    break
                rows.append(r)
            else:
                raise ValueError("Incomplete " + label)
            print(label)
            report(cmd, rows)
    raise ValueError("Missing completion line")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    extract(sys.stdin)
