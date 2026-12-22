"""Negative controls for anc/replay.py.

Run  python3 anc/control.py  from the directory that contains main.tex. It
copies main.tex and anc/replay.py into a temporary directory, changes one
printed constant at a time, and runs the replay on the changed copy. Every
change must make the replay fail with the expected check named in its
output, and an unchanged copy must pass. For the changed copies the digest
is switched off (REPLAY_SKIP_DIGEST=1), so a failure there comes from the
mathematical checks and the anchors, not from the digest. For three of the
changes the replay is also run with the digest switched on, and must then
report the digest. Standard library only.
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent

MUTATIONS = [
    ("decimal value of c", r"\approx1.2092", r"\approx1.2093", "printed decimals"),
    ("decimal value of v_1", r"\approx0.2841", r"\approx0.2814", "printed decimals"),
    ("table entry vol C_6(9)", r"& 0.020558", r"& 0.020559", "printed decimals"),
    ("table entry U_5/B_5", r"& 1.0445", r"& 1.0454", "printed decimals"),
    ("difference q_7 - nu_7", r"$0.4848$", r"$0.4884$", "printed decimals"),
    ("gap at n = 40", r"$22.3$", r"$22.4$", "printed decimals"),
    ("majorant coefficient", r"\frac{2c-1}{3}\cos2t", r"\frac{2c-1}{4}\cos2t", "anchor p(t)"),
    ("planar bound", r"\le\ \frac{\sqrt3}{9}\,n", r"\le\ \frac{\sqrt3}{8}\,n", "anchor planar bound"),
    ("Theorem B constant", r"{2\,d!\,\sin(\pi/N)}", r"{3\,d!\,\sin(\pi/N)}", "anchor Theorem B bound"),
    ("class-sum weights", r"\frac sN\det(G_l,G_{l+s})", r"\frac s{2N}\det(G_l,G_{l+s})", "anchor type formula"),
    ("circulant eigenvalue sign", r"\beta_j=\frac{(-1)^{j+1}\,i}", r"\beta_j=\frac{(-1)^{j}\,i}", "anchor beta_j"),
    ("linear term of tau", r"\tau_\mu(x)=(-1)^knx+O(x^3)", r"\tau_\mu(x)=(-1)^{k+1}nx+O(x^3)", "anchor linear term"),
    ("sign in the merge identity", r"=(-1)^{k+1}\,x_*^2\mu_t\mu_{t+1}", r"=(-1)^{k}\,x_*^2\mu_t\mu_{t+1}", "anchor merge trace"),
    ("Lemma 7.1 bound", r"\frac{(k+2)^2}{3k(k+1)} .", r"\frac{(k+2)^2}{3k(k+2)} .", "anchor Lemma 7.1"),
    ("number of compositions", r"There are $658007$ such tuples", r"There are $658008$ such tuples", "anchor count"),
    ("five-to-three margin", r"\ge\frac e4\ge\frac n{20},", r"\ge\frac e4\ge\frac n{10},", "anchor margin"),
    ("value of v_7(10)", r"v_7(10)=\frac{\sqrt3}{420}", r"v_7(10)=\frac{\sqrt3}{421}", "anchor example values"),
    ("comparison constant", r"36e^{-1/6}>27", r"36e^{-1/6}>28", "anchor compare 8"),
    ("definition of H", r"H=e-a-c+\frac{n\,ac}", r"H=e-a+c+\frac{n\,ac}", "anchor H"),
    ("determinant bound", r"$\det MM\tr\le n(n/d)^d$. Equality holds", r"$\det MM\tr\le n(n/d)^{d+1}$. Equality holds", "anchor Lemma 2.5"),
    ("start of the hand range", r"$3\nmid d$ and $n\ge18$", r"$3\nmid d$ and $n\ge17$", "anchor hand range start"),
    ("k in the hand range", r"$k=\lfloor d/3\rfloor\ge5$", r"$k=\lfloor d/3\rfloor\ge4$", "anchor hand range start"),
    ("selection bound N pi/4", r"$\sum_t\arctan b_t\ge N\pi/4>\pi$", r"$\sum_t\arctan b_t\ge N\pi/3>\pi$", "anchor selection b >= 1"),
    ("star order", r"$t\mapsto p_t=(k+1)t$", r"$t\mapsto p_t=kt$", "anchor star order"),
    ("lower bound for b alpha", r"$b\alpha=ab/(a+b)\ge\frac12$", r"$b\alpha=ab/(a+b)\ge\frac13$", "anchor b alpha, s gamma"),
    ("Gale place of a vertex", r"counterclockwise place $(m+1)a$", r"counterclockwise place $(m-1)a$", "anchor Gale places"),
    ("residue of 2(m+1)", r"$2(m+1)\equiv-1\pmod N$", r"$2(m+1)\equiv1\pmod N$", "anchor Gale places"),
]

DIGEST_ON = {"decimal value of c", "Theorem B constant", "number of compositions"}


def run(tmp, skip):
    env = dict(os.environ)
    if skip:
        env["REPLAY_SKIP_DIGEST"] = "1"
    else:
        env.pop("REPLAY_SKIP_DIGEST", None)
    r = subprocess.run([sys.executable, "anc/replay.py"], cwd=tmp, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
    return r.returncode, r.stdout


def main():
    ok = True
    original = (HERE / "main.tex").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        os.makedirs(os.path.join(tmp, "anc"))
        shutil.copy(str(HERE / "anc" / "replay.py"), os.path.join(tmp, "anc", "replay.py"))
        target = Path(tmp) / "main.tex"
        target.write_text(original)
        code, out = run(tmp, skip=False)
        print("unchanged copy, digest on: exit", code)
        ok &= code == 0 and "PASS all" in out
        for label, old, new, expected in MUTATIONS:
            if original.count(old) != 1:
                print("pattern not unique for", label)
                ok = False
                continue
            target.write_text(original.replace(old, new, 1))
            code, out = run(tmp, skip=True)
            hit = ("FAIL " + expected) in out
            print("%-30s exit %d, expected failure '%s' reported: %s" % (label, code, expected, hit))
            ok &= code != 0 and hit
            if label in DIGEST_ON:
                code2, out2 = run(tmp, skip=False)
                ok &= code2 != 0 and "FAIL digest binds main.tex" in out2
        target.write_text(original)
    print("PASS all negative controls" if ok else "FAIL negative controls")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
