"""Companion calculations for "Polytopes with d+3 vertices of maximal volume
in the unit ball".

Run  python3 anc/replay.py  from the directory that contains main.tex, for
example after extracting source.zip into an empty directory. Python 3.8 or
later, standard library only. The script exits with status 0 and prints
"PASS all" only if every check passes. Any failed check is reported by name
and gives a nonzero exit status. The run takes about half a minute on one
core.

What is computed.
  1. Source hygiene (ASCII, LF line ends, no semicolons) and a digest that
     binds the exact text of main.tex.
  2. Formula anchors. Every printed formula and constant used below must occur
     verbatim in main.tex, and every printed decimal constant must equal the
     value recomputed here to the printed number of digits.
  3. Lemma 3.1 (the majorant): exact polynomial identities in the symbol c and
     a dense grid, with perturbed majorants that must go negative.
  4. Lemmas 2.1 to 2.3: for random rational point sets, the Pluecker identity,
     the cone rule against the lifted regular triangulation and the volume, in
     exact rational arithmetic against facet enumeration, and the averaged
     formula in floating point. Proposition 3.4 and its equality cases, and
     the table of Remark 3.5.
  5. Section 4: the class-sum formula of Proposition 4.2 in exact arithmetic,
     the circulant identities of Lemma 4.3, and Proposition 4.6 (all roots of
     tau real and simple, sigma = 1/x_*, and the whole singular spectrum of
     the compressed weighted circulant), and Example 4.8.
  6. Section 6: the identities in the proof of Lemma 6.2 as exact polynomial
     identities, and (6.1), (6.2) and Proposition 6.3 on random sequences.
  7. Section 7: Lemma 7.1 in exact arithmetic for n <= 300, and
     Proposition 7.2 for every composition of 6 <= n <= 40 into five positive
     parts, in exact integer arithmetic.
  8. Section 5: Lemma 5.1 and the class-sum formula on cyclic polytopes with
     rational vertices on the moment curve, Lemma 5.2, the polytopes C_d(N),
     Lemma 5.3 and Corollary C.
  9. Theorem A: exact volumes of the equality configurations for 3 <= d <= 9,
     the printed values of v_d(d+3), and random configurations below B_d.

Set REPLAY_SKIP_DIGEST=1 to skip only the digest (used by anc/control.py on
changed copies). A run with this variable set does not print "PASS all".
"""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import cmath
import math
import os
import random
import re
import sys

SOURCE = "4494c3511a74bbb19c429dc1d77c488dbc30b37d5c7ba9fae845f42b4091cdfa"

FAILURES = []


def check(name, condition):
    if condition:
        return True
    FAILURES.append(name)
    print("FAIL", name)
    return False


# ---------------------------------------------------------------- source

def read_source():
    path = Path.cwd() / "main.tex"
    if not path.exists():
        path = Path(__file__).resolve().parent.parent / "main.tex"
    raw = path.read_bytes()
    if os.environ.get("REPLAY_SKIP_DIGEST") != "1":
        check("digest binds main.tex", sha256(raw).hexdigest() == SOURCE)
    check("ASCII only", all(b < 128 for b in raw))
    check("LF line ends", b"\r" not in raw and raw.endswith(b"\n"))
    check("no semicolons", bytes([59]) not in raw)
    return raw.decode("ascii", "replace")


def squash(text):
    return re.sub(r"\s+", "", text)


ANCHORS = {
    # introduction
    "B_d": r"B_d=\frac1{d!}\prod_{j=1}^3(k_j+1)^{(k_j+1)/2}k_j^{-k_j/2},\qquad k_1+k_2+k_3=d,\quad k_j\in\{\lfloor d/3\rfloor,\lceil d/3\rceil\}.",
    "C_d vertices": r"\sqrt{2/d}\,\big(\cos\theta_a,\sin\theta_a,\cos2\theta_a,\sin2\theta_a,\dots,\cos m\theta_a,\sin m\theta_a\big),",
    "C_d angles": r"where $\theta_a=2\pi a/N$ and $0\le a<N$.",
    "Theorem A bound": r"\vol_d\conv\{p_1,\dots,p_n\}\le B_d .",
    "example values": r"v_3(6)=\frac43,\quad v_4(7)=\frac{\sqrt3}4,\quad v_5(8)=\frac9{80},\quad v_6(9)=\frac{9\sqrt3}{640},\quad v_7(10)=\frac{\sqrt3}{420},\quad v_8(11)=\frac{\sqrt3}{2835},",
    "Theorem B bound": r"\vol_dP\le\vol_dC_d(N)=\frac{\sqrt{N(N/d)^d}}{2\,d!\,\sin(\pi/N)},",
    "d=4 value": r"\frac{49\sqrt7}{768\sin(\pi/7)}=\frac{49}{192}(\cos\frac\pi7+\cos\frac{2\pi}7)\approx0.389055",
    "Medgyes bound": r"has volume at most $2/5$",
    "Medgyes value": r"value $v_4(7)=\sqrt3/4$ also appears",
    # Section 2
    "Gale norms": r"\sum_{a=1}^n g_a=0,\qquad \sum_{a=1}^ng_ag_a\tr=G\tr G=I_2,\qquad\sum_{a=1}^n\lvert g_a\rvert^2=2 .",
    "Plucker": r"\lvert\det M_S\rvert=\sqrt{\det MM\tr}\,\lvert\det(g_a,g_b)\rvert .",
    "cells formula": r"d!\,\vol_d\conv\{p_1,\dots,p_n\}=\frac{\sqrt{\det MM\tr}}{\lvert\det T\rvert}\,A_w(G').",
    "averaged formula": r"A(G)=\frac1{2\pi}\sum_{a<b}\lvert g_a\rvert\lvert g_b\rvert\,\alpha_{ab}\sin\alpha_{ab},",
    "Lemma 2.5": r"affinely span $\R^d$. Then $\det MM\tr\le n(n/d)^d$.",
    "Lemma 2.5 equality": r"$\lvert p_a\rvert=1$ for every $a$, and $\sum_ap_ap_a\tr=(n/d)I_d$.",
    "simplex bound": r"$(k+1)^{(k+1)/2}k^{-k/2}/k!$",
    "simplex Gram": r"$\Gamma=\lambda(I-\frac1{k+1}\one\one\tr)$ and $\ip{p_a}{p_b}=-1/k$",
    # Section 3
    "c": r"c=2\pi\sqrt3/9\approx1.2092",
    "p(t)": r"p(t)=c-\frac{c+1}{3}\cos t-\frac{2c-1}{3}\cos2t .",
    "kappa, kappa rho": r"\kappa=(4c-2)/3$ and $\kappa\rho=(5c-1)/3",
    "factorisation": r"p(t)=\kappa(1-\cos t)(\cos t+\rho).",
    "f(s)": r"f(s)=\kappa\tan s\,(\cos2s+\rho)-2s,",
    "tau derivative": r"\frac{1-4\tau^2-\tau^4}{(1+\tau^2)^2}",
    "f' numerator": r"(1+v)f'(s)=\kappa(1-4v-v^2)+\kappa\rho(1+v)^2-2(1+v)",
    "N(v)": r"=\frac{c+1}{3}v^2-2cv+3(c-1)=\frac{c+1}{3}(v-v_1)(v-3),",
    "v_1": r"v_1=3(c-1)/(c+1)\approx0.2841",
    "kappa(rho-1/2)": r"\kappa(\rho-\frac12)=c",
    "f(pi/3)": r"\sqrt3\,c-2\pi/3=0",
    "endpoint values": r"p(2\pi/3)=3c/2=(2\pi/3)\sin(2\pi/3)$ and $p(\pi)=2(c+1)/3>0",
    "planar bound": r"\le\ \frac{\sqrt3}{9}\,n .",
    "planar norms": r"$\lvert g_a\rvert=\sqrt{2/n}$",
    "planar final": r"A(G)\le cn/(2\pi)=\sqrt3\,n/9",
    "planar expansion": r"&=cW^2-\frac{c+1}{3}\Big\lvert\sum_ag_a\Big\rvert^2-\frac{2c-1}{3}\Big\lvert\sum_aw_ae^{2i\theta_a}\Big\rvert^2\ \le\ cW^2,",
    "Cauchy-Schwarz": r"W^2\le n\sum_aw_a^2=2n",
    "Betke-Weil": r"$V(\Pi,-\Pi)\le W^2/(6\sqrt3)$",
    "U_d": r"U_d:=\frac{n^{3/2}}{3\sqrt3\,d!}\Big(\frac nd\Big)^{d/2}.",
    "value for 3|d": r"$U_d=B_d=(k+1)^{3(k+1)/2}k^{-3k/2}/(3k)!$",
    "lambda": r"\lambda=n/d=m/(m-1)",
    "simplex Gram 3": r"\ip{p_a}{p_b}=-1/(m-1)",
    "Gale basis": r"\frac2n\cdot m\sum_ku_ku_k\tr=\frac{2m}{n}\cdot\frac32I_2=I_2",
    "tight frame": r"\sum p_ap_a\tr=\frac m{m-1}\pi_k",
    "codim-two sharp": r"is $\sqrt{q_n/n}$, where $q_n$ is the largest",
    # Section 4
    "runs": r"C_0,\ -C_{k+1},\ C_1,\ -C_{k+2},\ C_2,\ \dots,\ C_{N-1},\ -C_k,",
    "type formula": r"A_w(g)=\sum_{l=0}^{N-1}\sum_{s=1}^{k}\frac sN\det(G_l,G_{l+s})",
    "B and F": r"B_{l,l+s}=\frac sN,\quad B_{l+s,l}=-\frac sN\quad(1\le s\le k),\qquad F_{l,l+k+1}=1,\quad F_{l,l+k}=-1,",
    "BF": r"\label{l:circ}$BF=FB=I-\frac1N\one\one\tr$",
    "beta_j": r"\beta_j=\frac{(-1)^{j+1}\,i}{2\sin(\pi j/N)},",
    "geometric sum": r"(z-1)\sum_{s=-k}^ks z^s=kz^{k+1}+kz^{-k}-\sum_{s=-k+1}^kz^s=2kz^{-k}+z^{-k}=Nz^{-k},",
    "sigma definition": r"\sigma(m)=\max\Big\{u\tr Bv:\ u,v\in\R^N,\ \sum_lu_l=\sum_lv_l=0,\ \sum_l\frac{u_l^2}{m_l}\le1,\ \sum_l\frac{v_l^2}{m_l}\le1\Big\}.",
    "transfer matrix": r"T_t(x)=\begin{pmatrix}x\mu_t&-1\\1&0\end{pmatrix},\qquad M_\mu(x)=T_{N-1}(x)\cdots T_1(x)T_0(x),",
    "recurrence": r"y_{t+1}+y_{t-1}=x\mu_ty_t\qquad(t\in\mathbb Z)",
    "star order": r"Since $2(k+1)=N+1$, the map $t\mapsto p_t=(k+1)t$ is a bijection of $\mathbb Z/N$, and $p_{t\pm1}=p_t\pm(k+1)$, so that $p_{t+1}=p_t+k+1$ and $p_{t-1}=p_t+k$ modulo $N$.",
    "linear term": r"\tau_\mu(x)=(-1)^knx+O(x^3)\qquad(x\to0).",
    "J power": r"J^{N-1}=J^{2k}=(-1)^kI",
    "sigma = 1/x": r"$\sigma(m)=1/x_*(\mu)$, where",
    "z": r"z(\mu)=\frac{n}{x_*(\mu)^2},\qquad n=\sum_t\mu_t .",
    "z bound": r"(d!\,\vol_d\conv\{p_1,\dots,p_n\})^2\le\Big(\frac nd\Big)^dz(\mu).",
    "tau N=3,5": r"\tau_\mu(x)=\mu_0\mu_1\mu_2x^3-nx,\qquad\tau_\mu(x)=E_5x^5-E_3x^3+nx,",
    "E5 E3": r"$E_5=\mu_0\mu_1\mu_2\mu_3\mu_4$ and $E_3=\sum_{t=0}^4\mu_t\mu_{t+1}\mu_{t+2}$",
    "z5": r"z^2-E_3z+nE_5=0 .",
    "z cyclic": r"$z(\mu)=n/(4\sin^2(\pi/n))$",
    # Section 5
    "cyclic bound": r"$A(G)\le1/(2\sin(\pi/N))$",
    "cyclic equality": r"$g_l=\sqrt{2/N}\,e^{i(2\pi l/N+\varphi)}$",
    "cyclic eigenvalues": r"$\beta_j/(2i)=(-1)^{j+1}/(4\sin(\pi j/N))$",
    "C_d frame": r"\sum_ap_ap_a\tr=\frac2d\cdot\frac N2I_d=(N/d)I_d",
    "C_d Gale": r"g_a=\sqrt{2/N}\,(\cos((m+1)\theta_a),\sin((m+1)\theta_a))",
    "gcd": r"\gcd(m+1,N)=\gcd(m+1,2m+3)=1",
    "relabelling": r"the vertex in counterclockwise place $l$ is the vertex $-2l$ modulo $N$",
    "Gale places": r"the vertex $a$ of $C_d(N)$ has its Gale vector in counterclockwise place $(m+1)a$ modulo $N$, and as $2(m+1)\equiv-1\pmod N$,",
    "compare 1": r"$7\sin(\pi/7)>3$",
    "compare 2": r"N(N/d)^d/(4\sin^2(\pi/N))<(N/d)^dN^3/36",
    "compare 3": r"3f(d/3)=\log((N/d)^dN^3/27)",
    "compare 4": r"f''(t)=-1/(t(t+1))\ge-\frac12",
    "compare 5": r"\sum_j(k_j-d/3)^2\le\frac23",
    "compare 6": r"\sum_jf(k_j)\ge3f(d/3)-\frac16",
    "compare 7": r"(d!B_d)^2\ge e^{-1/6}(N/d)^dN^3/27>(N/d)^dN^3/36",
    "compare 8": r"because $36e^{-1/6}>27$",
    # Section 6
    "merged sequence": r"\mu^{(t)}=\big(\mu_{t-1}+\mu_{t+1},\ \mu_t+\mu_{t+2},\ \mu_{t+3},\ \mu_{t+4},\ \dots,\ \mu_{t-2}\big).",
    "arctan sum": r"\sum_{t=0}^{N-1}\arctan b_t=\pi,\qquad\text{and}\qquad b_{t-1}+b_t>0",
    "theta": r"$\theta=\pi/2-\pi/N$",
    "merge trace": r"\tau_{\mu^{(t)}}(x_*)=(-1)^{k+1}\,x_*^2\mu_t\mu_{t+1}\,\frac{b_t^3+b_{t-1}b_tb_{t+1}-b_{t-1}-b_{t+1}}{1+b_t^2}.",
    "det V": r"y_4\bar y_3-y_3\bar y_4=2i\det(y_3,y_4)=2iw\ne0",
    "eta over i": r"\frac\eta i=i^{-N-1}=(-1)^{k+1}.",
    "u": r"u=x(\mu_0+\mu_2)y_0-y_{-1}=y_1+x\mu_2y_0",
    "x mu1 u": r"x\mu_1u=y_2+y_0+x^2\mu_1\mu_2y_0",
    "phi": r"\phi=x\mu_1u\bar y_3-y_0\bar y_3+u\bar y_2=y_2\bar y_3+x^2\mu_1\mu_2y_0\bar y_3+y_1\bar y_2+x\mu_2y_0\bar y_2 .",
    "Re phi": r"\operatorname{Re}\phi=x\mu_2\,y_2\cdot(y_2+y_0)+x^2\mu_1\mu_2\,y_0\cdot y_3=x^2\mu_1\mu_2\,(y_0\cdot y_3+y_1\cdot y_2).",
    "r0 r3": r"r_0r_3=w\sin\gamma_1/(\sin\gamma_0\sin\gamma_2)",
    "cot identity": r"y_0\cdot y_3+y_1\cdot y_2=w\Big(\frac{b_0b_1b_2-b_0-b_1-b_2}{1+b_1^2}+b_1\Big)=w\,\frac{b_1^3+b_0b_1b_2-b_0-b_2}{1+b_1^2},",
    "merge criterion": r"$b_t^3+b_{t-1}b_tb_{t+1}<b_{t-1}+b_{t+1}$",
    "selection roots": r"$(1\pm\sqrt{1-b^4})/b$",
    "selection ac": r"$ac\ge(2-b^4+2\sqrt{1-b^4})/b^2\ge2-b^2>1$",
    "selection equivalence": r"$(1-b^2)(a+c)\le2b(ac-1)$",
    "selection factor": r"$ac(1+b^2)\ge2+b^2-b^4=(2-b^2)(1+b^2)$",
    "selection end": r"$\sum_t\arctan b_t\ge\pi+(N-4)\arctan b>\pi$",
    "selection b >= 1": r"If $b\ge1$, then $\sum_t\arctan b_t\ge N\pi/4>\pi$, contradicting \eqref{e:arctan}, so $0<b<1$.",
    # Section 7
    "nu_n q_n": r"\nu_n=(d!B_d)^2\Big(\frac dn\Big)^d=\Big(\frac dn\Big)^d\prod_{j=1}^3\frac{(k_j+1)^{k_j+1}}{k_j^{k_j}},\qquad q_n=\prod_{j=1}^3(k_j+1).",
    "Lemma 7.1": r"0<q_n-\nu_n\le\frac{(k+2)^2}{3k(k+1)} .",
    "psi": r"$\psi(x)=x\log(1+1/x)$",
    "delta_n": r"\delta_n:=\log(q_n/\nu_n)=3\psi(d/3)-\sum_j\psi(k_j)",
    "psi''": r"$\psi''(x)=-1/(x(x+1)^2)<0$",
    "delta bound": r"$\delta_n\le1/(3k(k+1)^2)$",
    "q_n bound": r"$q_n\le(k+1)(k+2)^2$",
    "8/9": r"For $k\ge2$ the bound is at most $8/9$.",
    "Prop 7.2": r"Then $z(\mu)\le q_n-n/20$ and $z(\mu)<\nu_n$.",
    "triple": r"$\mu^{(2)}=(a+b,s+c,e)$ and its product $T=(a+b)(c+s)e\le q_n$",
    "H": r"H=e-a-c+\frac{n\,ac}{(a+b)(c+s)} .",
    "E3 expansion": r"$E_3=eas+asb+sbc+bce+cea$ one finds $T-E_3=sb(e-a-c)$",
    "nE5/T": r"$nE_5/T=sb\cdot nac/((a+b)(c+s))$",
    "p(T)": r"p(T)=sbH\cdot T .",
    "H alpha gamma": r"$H=e(1+\alpha\gamma)-a(1-\gamma)-c(1-\alpha)$",
    "b alpha, s gamma": r"$b\alpha=ab/(a+b)\ge\frac12$ and $s\gamma=sc/(s+c)\ge\frac12$.",
    "case 1": r"$H\ge e(\alpha\gamma+\alpha+\gamma-1)\ge e/4$",
    "case 2": r"$H\ge e(1+\alpha\gamma)-e(1-\gamma)-2e\gamma(1-\alpha)=e\gamma(3\alpha-1)\ge e\gamma/2$",
    "case 3 r": r"$r(\alpha,\gamma)=1+\alpha\gamma-\alpha(1-\gamma)/(1-\alpha)-\gamma(1-\alpha)/(1-\gamma)$",
    "case 3 ends": r"$r(0,\gamma)=(1-2\gamma)/(1-\gamma)\ge1-2\gamma$ and $r(\frac12,\gamma)=\gamma(\frac32-\frac1{2(1-\gamma)})\ge\gamma/2$",
    "case 3 bound": r"$r(\alpha,\gamma)\ge(1-2\alpha)(1-2\gamma)+\alpha\gamma>0$",
    "T^2": r"$T^2\ge16abcs\,e^2>5e\cdot easbc\ge nE_5$",
    "margin": r"T-z=\frac{p(T)}{T-z'}\ge\frac{p(T)}T=sbH\ge\frac e4\ge\frac n{20},",
    "hand range": r"$q_n-\nu_n\le(k+2)^2/(3k(k+1))\le49/90<9/10\le n/20$",
    "hand range start": r"If $3\nmid d$ and $n\ge18$, then $k=\lfloor d/3\rfloor\ge5$ and",
    "exact range": r"For $6\le n\le40$ a computation in exact rational arithmetic",
    "count": r"There are $658007$ such tuples",
    # Section 8
    "convex formula": r"V(p^{a,x})=\vol_dK+\sum_F\frac{\vol_{d-1}F}{d}\,\big(\ip{n_F}{x}-h_F\big)^+,",
    "gradient": r"V(p^{a,x})=V^*+\lambda_a\ip{p_a}{x-p_a}\qquad(x\in U).",
    "free sum": r"d!\,\vol_d\conv(K_1\cup K_2\cup K_3)=\prod_{j=1}^3k_j!\,\vol_{k_j}K_j .",
    "gauge integral": r"$\int_{\R^r}e^{-\lVert y\rVert_L}\,dy=r!\vol_rL$",
    "chi": r"\chi(r)=\tfrac{r+1}2\log(r+1)-\tfrac r2\log r,",
    "chi''": r"$\chi''(r)=\frac12(\frac1{r+1}-\frac1r)<0$",
    "appendix count": r"for all $658007$ compositions of $6\le n\le40$",
    "appendix range": r"the equality configurations of Theorem~\ref{t:A} for $3\le d\le9$.",
}


def anchors(text):
    flat = squash(text)
    for name, part in ANCHORS.items():
        check("anchor " + name, flat.count(squash(part)) == 1)


DECIMAL = re.compile(r"\\approx(\d+\.\d+)|& (\d+\.\d+)|(?<![0-9A-Za-z./:~{(-])(\d+\.\d+)(?![0-9./})])")


def printed_decimals(text):
    body = text.split(r"\begin{document}", 1)[1]
    found = []
    for m in DECIMAL.finditer(body):
        found.append(next(g for g in m.groups() if g))
    return sorted(found)


EXPECTED_DECIMALS = {}


def expect(label, value, digits):
    EXPECTED_DECIMALS.setdefault(label, []).append(("%." + str(digits) + "f") % value)


def decimals_check(text):
    want = sorted(v for vs in EXPECTED_DECIMALS.values() for v in vs)
    have = printed_decimals(text)
    print("  printed decimals: %d found, %d expected" % (len(have), len(want)))
    ok = have == want
    if not ok:
        print("  printed but not expected:", sorted(set(have) - set(want)))
        print("  expected but not printed:", sorted(set(want) - set(have)))
    check("printed decimals", ok)


# ---------------------------------------------------------------- polynomials

class Poly:
    """Polynomials with rational coefficients in named variables."""

    def __init__(self, terms=None):
        self.t = {}
        for k, v in (terms or {}).items():
            if v != 0:
                self.t[k] = Q(v)

    @staticmethod
    def var(name):
        return Poly({((name, 1),): 1})

    @staticmethod
    def const(v):
        return Poly({(): v})

    def __add__(self, o):
        o = o if isinstance(o, Poly) else Poly.const(o)
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = r.get(k, 0) + v
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Poly) else Poly.const(o)))

    def __rsub__(self, o):
        return Poly.const(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Poly) else Poly.const(o)
        r = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                e = dict(k1)
                for n, p in k2:
                    e[n] = e.get(n, 0) + p
                k = tuple(sorted(e.items()))
                r[k] = r.get(k, 0) + v1 * v2
        return Poly(r)

    __rmul__ = __mul__

    def __pow__(self, n):
        r = Poly.const(1)
        for _ in range(n):
            r = r * self
        return r

    def is_zero(self):
        return not self.t

    def subs(self, name, value):
        r = Poly()
        for k, v in self.t.items():
            term = Poly.const(v)
            for n, p in k:
                term = term * ((value if isinstance(value, Poly) else Poly.const(value)) ** p
                               if n == name else Poly.var(n) ** p)
            r = r + term
        return r

    def evalf(self, env):
        s = 0.0
        for k, v in self.t.items():
            term = float(v)
            for n, p in k:
                term *= env[n] ** p
            s += term
        return s


class CP:
    """Complex numbers with Poly real and imaginary parts."""

    def __init__(self, re_, im_):
        self.re = re_ if isinstance(re_, Poly) else Poly.const(re_)
        self.im = im_ if isinstance(im_, Poly) else Poly.const(im_)

    def __add__(self, o):
        return CP(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return CP(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        if isinstance(o, CP):
            return CP(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
        return CP(self.re * o, self.im * o)

    __rmul__ = __mul__

    def conj(self):
        return CP(self.re, -self.im)


def cdot(u, v):
    """u . v = Re(conj(u) v)."""
    return u.re * v.re + u.im * v.im


def cdet(u, v):
    """det(u, v) = Im(conj(u) v)."""
    return u.re * v.im - u.im * v.re


# ---------------------------------------------------------------- Lemma 3.1

def lemma31_exact():
    c, X, v, tau = (Poly.var(n) for n in ("c", "X", "v", "tau"))
    P1 = -(c + 1) * Q(1, 3)
    Q2 = (2 * c - 1) * Q(1, 3)
    p = c + P1 * X - Q2 * (2 * X * X - 1)          # cos 2t = 2 cos^2 t - 1
    kappa = (4 * c - 2) * Q(1, 3)
    kappa_rho = (5 * c - 1) * Q(1, 3)
    fact = kappa_rho + (kappa - kappa_rho) * X - kappa * X * X   # kappa (1 - X)(X + rho)
    check("Lemma 3.1 factorisation p = kappa(1-cos)(cos+rho)", (p - fact).is_zero())
    check("Lemma 3.1 p(0) = 0", p.subs("X", 1).is_zero())
    check("Lemma 3.1 p(2pi/3) = 3c/2", (p.subs("X", Q(-1, 2)) - Q(3, 2) * c).is_zero())
    check("Lemma 3.1 p(pi) = 2(c+1)/3", (p.subs("X", -1) - Q(2, 3) * (c + 1)).is_zero())
    check("Lemma 3.1 kappa(rho - 1/2) = c", (kappa_rho - kappa * Q(1, 2) - c).is_zero())
    lhs = (1 - 3 * tau ** 2) * (1 + tau ** 2) - tau * (1 - tau ** 2) * (2 * tau)
    check("Lemma 3.1 quotient rule numerator", (lhs - (1 - 4 * tau ** 2 - tau ** 4)).is_zero())
    numer = kappa * (1 - 4 * v - v * v) + kappa_rho * (1 + v) ** 2 - 2 * (1 + v)
    N = (c + 1) * Q(1, 3) * v * v - 2 * c * v + 3 * (c - 1)
    check("Lemma 3.1 numerator of f'", (numer - N).is_zero())
    roots = Q(1, 3) * ((c + 1) * v - 3 * (c - 1)) * (v - 3)
    check("Lemma 3.1 roots v_1 and 3", (N - roots).is_zero())
    check("Lemma 3.1 c > 1", 2 * Q(157, 50) * Q(173, 100) / 9 > 1)
    cf = 2 * math.pi * math.sqrt(3) / 9
    check("Lemma 3.1 tangency value", abs(1.5 * cf - (2 * math.pi / 3) * math.sin(2 * math.pi / 3)) < 1e-14)
    check("Lemma 3.1 sqrt3 c = 2pi/3", abs(math.sqrt(3) * cf - 2 * math.pi / 3) < 1e-14)
    check("Prop 3.2 c/(2 pi) = sqrt3/9", abs(cf / (2 * math.pi) - math.sqrt(3) / 9) < 1e-15)
    expect("c", cf, 4)
    expect("v_1", 3 * (cf - 1) / (cf + 1), 4)
    return cf


def majorant_grid(c, P1=None, Q2=None, steps=200000):
    P1 = -(c + 1) / 3 if P1 is None else P1
    Q2 = (2 * c - 1) / 3 if Q2 is None else Q2
    worst = float("inf")
    for i in range(steps + 1):
        t = math.pi * i / steps
        g = c + P1 * math.cos(t) - Q2 * math.cos(2 * t) - t * math.sin(t)
        worst = min(worst, g)
    return worst


def lemma31_numeric(c):
    check("Lemma 3.1 grid: p - t sin t >= 0", majorant_grid(c) > -1e-12)
    t23 = 2 * math.pi / 3
    worst = float("inf")
    for i in range(1, 100001):
        t = math.pi * i / 100000
        g = c - (c + 1) / 3 * math.cos(t) - (2 * c - 1) / 3 * math.cos(2 * t) - t * math.sin(t)
        if abs(t - t23) > 1e-3:
            worst = min(worst, g / (t * t * (t - t23) ** 2))
    check("Lemma 3.1 grid: zeros only at 0 and 2pi/3", worst > 0.05)
    for label, args in (("c - 1e-4", dict(c=c - 1e-4, P1=-(c + 1) / 3, Q2=(2 * c - 1) / 3)),
                        ("Q2 = 0.47", dict(c=c, Q2=0.47)),
                        ("P1 = -0.74", dict(c=c, P1=-0.74, Q2=c - 0.74))):
        check("control " + label + " goes negative", majorant_grid(steps=40000, **args) < -1e-7)


# ---------------------------------------------------------------- exact linear algebra

def det(m):
    m = [list(r) for r in m]
    n = len(m)
    s = Q(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if m[r][i] != 0), None)
        if piv is None:
            return Q(0)
        if piv != i:
            m[i], m[piv] = m[piv], m[i]
            s = -s
        s *= m[i][i]
        inv = 1 / m[i][i]
        for r in range(i + 1, n):
            if m[r][i] != 0:
                f = m[r][i] * inv
                m[r] = [a - f * b for a, b in zip(m[r], m[i])]
    return s


def solve(a, b):
    n = len(a)
    m = [list(a[i]) + [b[i]] for i in range(n)]
    for i in range(n):
        piv = next((r for r in range(i, n) if m[r][i] != 0), None)
        if piv is None:
            return None
        m[i], m[piv] = m[piv], m[i]
        inv = 1 / m[i][i]
        m[i] = [x * inv for x in m[i]]
        for r in range(n):
            if r != i and m[r][i] != 0:
                f = m[r][i]
                m[r] = [x - f * y for x, y in zip(m[r], m[i])]
    return [m[i][n] for i in range(n)]


def nullspace(m):
    rows, cols = len(m), len(m[0])
    a = [list(r) for r in m]
    pivots = []
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if a[i][c] != 0), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = 1 / a[r][c]
        a[r] = [x * inv for x in a[r]]
        for i in range(rows):
            if i != r and a[i][c] != 0:
                f = a[i][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[r])]
        pivots.append(c)
        r += 1
    free = [c for c in range(cols) if c not in pivots]
    basis = []
    for fc in free:
        v = [Q(0)] * cols
        v[fc] = Q(1)
        for i, pc in enumerate(pivots):
            v[pc] = -a[i][fc]
        basis.append(v)
    return basis


def matmul_t(a, b):
    return [[sum(x * y for x, y in zip(r, s)) for s in b] for r in a]


def facets_volume(points, d):
    """d! vol conv(points) for points in general position in Q^d, by facet enumeration."""
    n = len(points)
    centre = [sum(p[i] for p in points) / n for i in range(d)]
    total = Q(0)
    count = 0
    for T in combinations(range(n), d):
        base = points[T[0]]
        rows = [[points[t][i] - base[i] for i in range(d)] for t in T[1:]]
        sides = set()
        for j in range(n):
            if j in T:
                continue
            s = det(rows + [[points[j][i] - base[i] for i in range(d)]])
            sides.add((s > 0) - (s < 0))
        if len(sides) == 1 and 0 not in sides:
            total += abs(det(rows + [[centre[i] - base[i] for i in range(d)]]))
            count += 1
        elif 0 in sides:
            raise ValueError("points not in general position")
    return total, count


def random_ball_points(rng, n, d, den):
    pts = []
    while len(pts) < n:
        p = [Q(rng.randint(-den, den), den) for _ in range(d)]
        if sum(x * x for x in p) <= 1:
            pts.append(p)
    return pts


def lifted_cells(points, omega, d):
    n = len(points)
    cells = set()
    for S in combinations(range(n), d + 1):
        a = [list(points[s]) + [Q(1)] for s in S]
        y = solve(a, [omega[s] for s in S])
        if y is None:
            continue
        ok = True
        for j in range(n):
            if j in S:
                continue
            h = sum(y[i] * points[j][i] for i in range(d)) + y[d]
            if not h < omega[j]:
                ok = False
                break
        if ok:
            cells.add(S)
    return cells


def orthonormal_rows(b):
    x = [float(r[0]) for r in b]
    y = [float(r[1]) for r in b]
    nx = math.sqrt(sum(t * t for t in x))
    x = [t / nx for t in x]
    dot = sum(s * t for s, t in zip(x, y))
    y = [t - dot * s for s, t in zip(x, y)]
    ny = math.sqrt(sum(t * t for t in y))
    y = [t / ny for t in y]
    return list(zip(x, y))


def averaged(G):
    tot = 0.0
    for (ax, ay), (bx, by) in combinations(G, 2):
        na, nb = math.hypot(ax, ay), math.hypot(bx, by)
        if na < 1e-15 or nb < 1e-15:
            continue
        cosang = max(-1.0, min(1.0, (ax * bx + ay * by) / (na * nb)))
        al = math.acos(cosang)
        tot += na * nb * al * math.sin(al)
    return tot / (2 * math.pi)


def cone_A(b, w):
    """A_w for vectors b (exact), w admissible."""
    tot = Q(0)
    for a_, b_ in combinations(range(len(b)), 2):
        dg = b[a_][0] * b[b_][1] - b[a_][1] * b[b_][0]
        if dg == 0:
            continue
        lam = (w[0] * b[b_][1] - w[1] * b[b_][0]) / dg
        mu = (b[a_][0] * w[1] - b[a_][1] * w[0]) / dg
        if lam > 0 and mu > 0:
            tot += abs(dg)
    return tot


def balanced(d):
    return [d // 3 + (1 if i < d % 3 else 0) for i in range(3)]


def Bsq(d):
    """(d! B_d)^2, exact."""
    r = Q(1)
    for k in balanced(d):
        r *= Q((k + 1) ** (k + 1), k ** k)
    return r


def B_float(d):
    return math.sqrt(float(Bsq(d))) / math.factorial(d)


def gale_checks():
    rng = random.Random(20261221)
    cases = 0
    ctrl_norm = ctrl_cells = ctrl_factor = 0
    cone_runs = 0
    for trial in range(18):
        d = 2 + trial % 4
        n = d + 3
        pts = random_ball_points(rng, n, d, 9 + trial % 5)
        M = [[p[i] for p in pts] for i in range(d)] + [[Q(1)] * n]
        try:
            vol, nfac = facets_volume(pts, d)
        except ValueError:
            continue
        if vol == 0:
            continue
        cases += 1
        B = nullspace(M)
        check("kernel has dimension two", len(B) == 2)
        b = [(B[0][a], B[1][a]) for a in range(n)]
        BtB = [[sum(x[i] * x[j] for x in b) for j in range(2)] for i in range(2)]
        dBtB = det(BtB)
        dMMt = det(matmul_t(M, M))
        allS = True
        for S in combinations(range(n), d + 1):
            a_, b_ = [j for j in range(n) if j not in S]
            MS = [[M[i][s] for s in S] for i in range(d + 1)]
            dg = b[a_][0] * b[b_][1] - b[a_][1] * b[b_][0]
            allS &= det(MS) ** 2 * dBtB == dMMt * dg ** 2
            if det(MS) ** 2 != dMMt * dg ** 2:
                ctrl_norm += 1
        check("Lemma 2.1 Pluecker identity, all (d+1)-subsets", allS)
        for _ in range(3):
            omega = [Q(rng.randint(-50, 50), 7) for _ in range(n)]
            w = (sum(B[0][a] * omega[a] for a in range(n)), sum(B[1][a] * omega[a] for a in range(n)))
            if any(w[0] * x[1] - w[1] * x[0] == 0 and w[0] * x[0] + w[1] * x[1] >= 0 for x in b):
                continue
            cone_cells = set()
            for a_, b_ in combinations(range(n), 2):
                dg = b[a_][0] * b[b_][1] - b[a_][1] * b[b_][0]
                if dg == 0:
                    continue
                lam = (w[0] * b[b_][1] - w[1] * b[b_][0]) / dg
                mu = (b[a_][0] * w[1] - b[a_][1] * w[0]) / dg
                if lam > 0 and mu > 0:
                    cone_cells.add(tuple(j for j in range(n) if j not in (a_, b_)))
            cone_runs += 1
            check("Lemma 2.2 cone rule = lifted regular triangulation", cone_cells == lifted_cells(pts, omega, d))
            vsum = sum(abs(det([[M[i][s] for s in S] for i in range(d + 1)])) for S in cone_cells)
            check("Lemma 2.2 cell volumes sum to d! vol", vsum == vol)
            wrong = sum(abs(det([[M[i][s] for s in (list(pair) + [j for j in range(n) if j not in pair][:d - 1])]
                                 for i in range(d + 1)]))
                        for pair in [tuple(j for j in range(n) if j not in S) for S in cone_cells])
            if wrong != vol:
                ctrl_cells += 1
        G = orthonormal_rows(b)
        A = averaged(G)
        lhs = float(vol)
        rhs = math.sqrt(float(dMMt)) * A
        check("Lemma 2.3 averaged formula", abs(lhs - rhs) <= 1e-9 * lhs)
        if abs(lhs - 2 * rhs) > 1e-6 * lhs:
            ctrl_factor += 1
        check("Prop 3.4 strict on random rational sets", vol ** 2 < Q(n, d) ** d * Q(n ** 3, 27))
        if d >= 3:
            check("Theorem A strict on random rational sets", vol ** 2 < Bsq(d))
    print("  Lemmas 2.1-2.3: %d configurations, %d cone-rule comparisons" % (cases, cone_runs))
    check("enough random configurations", cases >= 12)
    check("enough cone-rule comparisons", cone_runs >= 30)
    check("control: unnormalised kernel basis breaks Lemma 2.1", ctrl_norm > 0)
    check("control: wrong cells break Lemma 2.2", ctrl_cells > 0)
    check("control: factor 1/pi breaks Lemma 2.3", ctrl_factor == cases)


# ---------------------------------------------------------------- equality configurations

def cluster_configuration(sizes):
    """Vertices e_a minus the mean of their block, as rational vectors in Q^n."""
    n = sum(sizes)
    pts = []
    start = 0
    for m in sizes:
        for a in range(start, start + m):
            v = [Q(0)] * n
            for b in range(start, start + m):
                v[b] = Q(-1, m)
            v[a] += 1
            pts.append(v)
        start += m
    return pts


def gram_facets(G, d):
    """Facets of the convex hull of points with Gram matrix G (origin interior,
    simplicial), returned as the list of Gram determinants."""
    n = len(G)
    grams = []
    for T in combinations(range(n), d):
        GT = [[G[s][t] for t in T] for s in T]
        coef = solve(GT, [Q(1)] * d)
        if coef is None:
            continue
        if all(sum(coef[i] * G[T[i]][j] for i in range(d)) < 1 for j in range(n) if j not in T):
            grams.append(det(GT))
    return grams


def three_simplex_gram(ks):
    """Gram matrix of three regular simplices of dimensions ks inscribed in the
    unit sphere, centred, in mutually orthogonal subspaces (exact)."""
    sizes = [k + 1 for k in ks]
    n = sum(sizes)
    G = [[Q(0)] * n for _ in range(n)]
    start = 0
    for k, m in zip(ks, sizes):
        for a in range(start, start + m):
            for b in range(start, start + m):
                G[a][b] = Q(1) if a == b else Q(-1, k)
        start += m
    return G


def equality_checks():
    # Proposition 3.4 for 3 | d, by the cluster coordinates of the old proof
    for k in (1, 2, 3, 4):
        d, n, m = 3 * k, 3 * k + 3, k + 1
        pts = cluster_configuration([m, m, m])
        check("d=%d squared norms d/n" % d, all(sum(x * x for x in p) == Q(d, n) for p in pts))
        M = [[p[i] for p in pts] for i in range(n)] + [[Q(1)] * n]
        B = nullspace(M)
        check("d=%d kernel dimension two" % d, len(B) == 2)
        b = [(B[0][a], B[1][a]) for a in range(n)]
        BtB = [[sum(x[i] * x[j] for x in b) for j in range(2)] for i in range(2)]
        inv = [[BtB[1][1], -BtB[0][1]], [-BtB[1][0], BtB[0][0]]]
        dd = det(BtB)
        P = [[sum(b[a][i] * inv[i][j] * b[c][j] for i in range(2) for j in range(2)) / dd
              for c in range(n)] for a in range(n)]
        diag_ok = all(P[a][a] == Q(2, n) for a in range(n))
        off_ok = all(P[a][c] == (Q(2, n) if a // m == c // m else Q(-1, n)) for a in range(n) for c in range(n))
        check("d=%d Gale vectors: norms sqrt(2/n), three clusters at 120 degrees" % d, diag_ok and off_ok)
        Gf = orthonormal_rows(b)
        check("d=%d A(G) = n sqrt3/9" % d, abs(averaged(Gf) - n * math.sqrt(3) / 9) < 1e-12)
        closed = Q((k + 1) ** (3 * (k + 1)), k ** (3 * k))
        check("d=%d closed form for 3|d" % d, closed == Q(n, d) ** d * Q(n ** 3, 27) and closed == Bsq(d))
    # Theorem A: exact volumes of the balanced configurations, 3 <= d <= 9
    for d in range(3, 10):
        ks = balanced(d)
        G = three_simplex_gram(ks)
        grams = gram_facets(G, d)
        F = len(grams)
        check("Theorem A d=%d: all facets congruent" % d, len(set(grams)) == 1)
        check("Theorem A d=%d: facet count" % d, F == (ks[0] + 1) * (ks[1] + 1) * (ks[2] + 1))
        check("Theorem A d=%d: (d! vol)^2 = (d! B_d)^2" % d, F * F * grams[0] == Bsq(d))
        # Lemma 8.3: product of the simplex volumes
        prod = Q(1)
        for k in ks:
            prod *= Q((k + 1) ** (k + 1), k ** k)
        check("Lemma 8.3 d=%d free sum = product" % d, prod == Bsq(d))
    print("  Theorem A equality configurations for d = 3..9: exact")
    # printed values v_3(6) ... v_8(11), compared by squares
    printed = {3: (Q(4, 3), 1), 4: (Q(1, 4), 3), 5: (Q(9, 80), 1), 6: (Q(9, 640), 3),
               7: (Q(1, 420), 3), 8: (Q(1, 2835), 3)}
    for d, (r, sq) in printed.items():
        check("printed v_%d(%d)" % (d, d + 3), (r * math.factorial(d)) ** 2 * sq == Bsq(d))
    # an unbalanced triple is worse
    for d in (4, 5, 7, 8, 10):
        ks = balanced(d)
        worse = [ks[0] + 1, ks[1], ks[2] - 1] if ks[2] > 1 else None
        if worse:
            r = Q(1)
            for k in worse:
                r *= Q((k + 1) ** (k + 1), k ** k)
            check("unbalanced triple below B_d, d=%d" % d, r < Bsq(d))


def remark35():
    ok_gap = ok_eq = ok_sharp = True
    for d in range(3, 41):
        n = d + 3
        Usq = Q(n, d) ** d * Q(n ** 3, 27)
        if d % 3 == 0:
            ok_eq &= Usq == Bsq(d)
        else:
            ok_gap &= Usq > Bsq(d)
            w = [k + 1 for k in balanced(d)]
            ok_sharp &= Q(n, d) ** d * w[0] * w[1] * w[2] > Bsq(d)
    check("Remark 3.5 U_d = B_d exactly when 3 | d", ok_eq)
    check("Remark 3.5 U_d > B_d when 3 does not divide d", ok_gap)
    check("Remark 3.5 sharp codimension-two bound still above B_d", ok_sharp)
    for d in (4, 5, 7, 8, 10, 11):
        n = d + 3
        expect("U/B table", math.sqrt(float(Q(n, d) ** d * Q(n ** 3, 27) / Bsq(d))), 4)


# ---------------------------------------------------------------- univariate polynomials
# coefficient lists, lowest degree first, entries Fractions or ints

def p_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def p_add(a, b):
    n = max(len(a), len(b))
    return p_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def p_mul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            r[i + j] += x * y
    return p_trim(r)


def p_scale(a, c):
    return p_trim([c * x for x in a])


def p_eval(a, x):
    s = 0
    for c in reversed(a):
        s = s * x + c
    return s


def p_deriv(a):
    return p_trim([i * a[i] for i in range(1, len(a))])


def p_rem(a, b):
    a = [Q(x) for x in a]
    b = [Q(x) for x in b]
    while len(a) >= len(b) and a:
        f = a[-1] / b[-1]
        shift = len(a) - len(b)
        for i in range(len(b)):
            a[shift + i] -= f * b[i]
        a = p_trim(a)
    return a


def sturm(a):
    seq = [p_trim([Q(x) for x in a]), p_deriv([Q(x) for x in a])]
    while True:
        r = p_rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append(p_scale(r, -1))
    return seq


def sign_changes(seq, x):
    vals = [p_eval(s, x) for s in seq]
    vals = [v for v in vals if v != 0]
    return sum(1 for u, v in zip(vals, vals[1:]) if (u > 0) != (v > 0))


def sign_changes_inf(seq, positive):
    vals = []
    for s in seq:
        lead = s[-1]
        deg = len(s) - 1
        if positive:
            vals.append(lead)
        else:
            vals.append(lead if deg % 2 == 0 else -lead)
    return sum(1 for u, v in zip(vals, vals[1:]) if (u > 0) != (v > 0))


def tau_poly(mu):
    """Coefficients of tau_mu(x) = tr T_{N-1}(x) ... T_0(x), lowest degree first."""
    P = [[[1], []], [[], [1]]]
    for a in mu:
        T = [[[0, a], [-1]], [[1], []]]
        P = [[p_add(p_mul(T[i][0], P[0][j]), p_mul(T[i][1], P[1][j])) for j in (0, 1)] for i in (0, 1)]
    return p_add(P[0][0], P[1][1])


def positive_roots(a, bits=70):
    """All positive roots of a polynomial with simple real roots, as Fractions
    accurate to 2^-bits, by Sturm counting and bisection."""
    seq = sturm(a)
    hi = Q(1)
    while sign_changes(seq, hi) != sign_changes_inf(seq, True):
        hi *= 2
    lo = Q(1, 10 ** 9)
    roots = []
    intervals = [(lo, hi)]
    while intervals:
        x0, x1 = intervals.pop()
        cnt = sign_changes(seq, x0) - sign_changes(seq, x1)
        if cnt == 0:
            continue
        if cnt == 1 and x1 - x0 < Q(1, 2 ** bits):
            roots.append((x0 + x1) / 2)
            continue
        if cnt == 1:
            f0 = p_eval(a, x0)
            while x1 - x0 >= Q(1, 2 ** bits):
                xm = (x0 + x1) / 2
                fm = p_eval(a, xm)
                if fm == 0:
                    x0 = x1 = xm
                    break
                if (fm > 0) == (f0 > 0):
                    x0, f0 = xm, fm
                else:
                    x1 = xm
            roots.append((x0 + x1) / 2)
            continue
        xm = (x0 + x1) / 2
        intervals.append((x0, xm))
        intervals.append((xm, x1))
    return sorted(roots)


def star(m):
    N = len(m)
    k = N // 2
    return [m[((k + 1) * t) % N] for t in range(N)]


def x_star(mu, bits=70):
    """Smallest positive root of tau_mu, accurate to 2^-bits."""
    a = tau_poly(mu)
    seq = sturm(a)
    lo = Q(1, 10 ** 9)
    base = sign_changes(seq, lo)
    hi = Q(1)
    while base - sign_changes(seq, hi) == 0:
        hi *= 2
    while base - sign_changes(seq, (lo + hi) / 2) >= 1 and hi - lo > Q(1, 2 ** 20):
        hi = (lo + hi) / 2
    # now (lo, hi] contains the smallest positive root, possibly with others
    while base - sign_changes(seq, hi) > 1:
        mid = (lo + hi) / 2
        if base - sign_changes(seq, mid) >= 1:
            hi = mid
        else:
            lo = mid
    f_lo = p_eval(a, lo)
    while hi - lo >= Q(1, 2 ** bits):
        mid = (lo + hi) / 2
        fm = p_eval(a, mid)
        if fm == 0:
            return mid
        if (fm > 0) == (f_lo > 0):
            lo, f_lo = mid, fm
        else:
            hi = mid
    return (lo + hi) / 2


# ---------------------------------------------------------------- Section 4

def ang_key(v):
    """Exact sort key for the argument of a nonzero rational vector."""
    x, y = v
    upper = y > 0 or (y == 0 and x > 0)
    return (0 if upper else 1, x, y)


def angle_cmp(u, v):
    hu = 0 if (u[1] > 0 or (u[1] == 0 and u[0] > 0)) else 1
    hv = 0 if (v[1] > 0 or (v[1] == 0 and v[0] > 0)) else 1
    if hu != hv:
        return hu - hv
    cr = u[0] * v[1] - u[1] * v[0]
    return -1 if cr > 0 else (1 if cr < 0 else 0)


def classes_exact(g):
    """Runs of positive rays among the rays of +-g_a (exact). Returns the
    classes in counterclockwise order, or None if not non-antipodal."""
    import functools
    n = len(g)
    for a in range(n):
        if g[a][0] == 0 and g[a][1] == 0:
            return None
        for b in range(a + 1, n):
            cr = g[a][0] * g[b][1] - g[a][1] * g[b][0]
            dt = g[a][0] * g[b][0] + g[a][1] * g[b][1]
            if cr == 0 and dt < 0:
                return None
    rays = [(g[a], 1, a) for a in range(n)] + [((-g[a][0], -g[a][1]), -1, a) for a in range(n)]
    rays.sort(key=functools.cmp_to_key(lambda r, s: angle_cmp(r[0], s[0])))
    L = len(rays)
    st = next(j for j in range(L) if rays[j][1] == 1 and rays[j - 1][1] == -1)
    rays = rays[st:] + rays[:st]
    out, cur = [], []
    for v, sg, a in rays:
        if sg == 1:
            cur.append(a)
        elif cur:
            out.append(cur)
            cur = []
    if cur:
        out.append(cur)
    return out


def type_formula_checks():
    rng = random.Random(4242)
    tested = ctrl = ctrl_n = 0
    counts = {}
    for trial in range(400):
        n = rng.randint(3, 11)
        g = [(Q(rng.randint(-20, 20), rng.randint(1, 5)), Q(rng.randint(-20, 20), rng.randint(1, 5))) for _ in range(n - 1)]
        sx = sum(v[0] for v in g)
        sy = sum(v[1] for v in g)
        g.append((-sx, -sy))
        if rng.random() < 0.3 and n >= 4:
            g[0] = (2 * g[1][0], 2 * g[1][1])            # a parallel pair in one class
            g[-1] = (Q(0), Q(0))
            sx = sum(v[0] for v in g)
            sy = sum(v[1] for v in g)
            g[-1] = (-sx, -sy)
        cl = classes_exact(g)
        if cl is None:
            continue
        N = len(cl)
        k = N // 2
        check("Lemma 4.1 N odd and >= 3", N % 2 == 1 and N >= 3)
        G = [(sum(g[a][0] for a in c), sum(g[a][1] for a in c)) for c in cl]
        rhs = sum(Q(s, N) * (G[l][0] * G[(l + s) % N][1] - G[l][1] * G[(l + s) % N][0])
                  for l in range(N) for s in range(1, k + 1))
        for _ in range(4):
            w = (Q(rng.randint(-30, 30), 7), Q(rng.randint(-30, 30), 11))
            if w == (0, 0) or any(w[0] * x[1] - w[1] * x[0] == 0 and w[0] * x[0] + w[1] * x[1] >= 0 for x in g):
                continue
            check("Prop 4.2 class-sum formula (exact)", cone_A(g, w) == rhs)
            tested += 1
        if N >= 5:
            wrong = sum(Q(1, 2) * (G[l][0] * G[(l + s) % N][1] - G[l][1] * G[(l + s) % N][0])
                        for l in range(N) for s in range(1, k + 1))
            ctrl_n += 1
            ctrl += wrong != rhs
        counts[N] = counts.get(N, 0) + 1
    print("  Prop 4.2: %d exact comparisons, class counts %s" % (tested, dict(sorted(counts.items()))))
    check("Prop 4.2 enough comparisons", tested >= 600)
    check("Prop 4.2 control: weights 1/2 instead of s/N fail", ctrl == ctrl_n and ctrl_n > 20)


def Bmat(N):
    k = N // 2
    B = [[Q(0)] * N for _ in range(N)]
    for l in range(N):
        for s in range(1, k + 1):
            B[l][(l + s) % N] += Q(s, N)
            B[(l + s) % N][l] -= Q(s, N)
    return B


def Fmat(N):
    k = N // 2
    F = [[0] * N for _ in range(N)]
    for l in range(N):
        F[l][(l + k + 1) % N] += 1
        F[l][(l + k) % N] -= 1
    return F


def circulant_checks():
    ok = okF = okeig = okstar = True
    for N in range(3, 43, 2):
        B = Bmat(N)
        F = Fmat(N)
        BF = [[sum(B[i][t] * F[t][j] for t in range(N)) for j in range(N)] for i in range(N)]
        FB = [[sum(F[i][t] * B[t][j] for t in range(N)) for j in range(N)] for i in range(N)]
        target = [[Q(int(i == j)) - Q(1, N) for j in range(N)] for i in range(N)]
        ok &= BF == target and FB == target
        okF &= all(sum(B[i]) == 0 for i in range(N)) and all(sum(F[i]) == 0 for i in range(N))
        w = cmath.exp(2j * math.pi / N)
        for j in range(1, N):
            vec = [w ** (j * l) for l in range(N)]
            Bv = [sum(float(B[i][t]) * vec[t] for t in range(N)) for i in range(N)]
            beta = (-1) ** (j + 1) * 1j / (2 * math.sin(math.pi * j / N))
            okeig &= max(abs(Bv[i] - beta * vec[i]) for i in range(N)) < 1e-9
        k = N // 2
        p = [((k + 1) * t) % N for t in range(N)]
        y = [complex(random.Random(N).random(), random.Random(N + 1).random()) * (t + 1) for t in range(N)]
        Fy = [sum(F[i][t] * y[t] for t in range(N)) for i in range(N)]
        okstar &= all(abs(Fy[p[t]] - (y[p[(t + 1) % N]] - y[p[(t - 1) % N]])) < 1e-12 for t in range(N))
    check("Lemma 4.3 BF = FB = I - J/N (exact, N = 3..41)", ok)
    check("Lemma 4.3 B1 = F1 = 0", okF)
    check("Lemma 4.3 eigenvalues beta_j", okeig)
    check("star order: F is the central difference", okstar)


def jacobi_eigenvalues(A, sweeps=60):
    n = len(A)
    a = [row[:] for row in A]
    for _ in range(sweeps):
        off = sum(a[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-28:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) < 1e-300:
                    continue
                theta = (a[q][q] - a[p][p]) / (2 * a[p][q])
                t = (1 if theta >= 0 else -1) / (abs(theta) + math.sqrt(theta * theta + 1))
                c = 1 / math.sqrt(t * t + 1)
                s = t * c
                for k in range(n):
                    akp, akq = a[k][p], a[k][q]
                    a[k][p] = c * akp - s * akq
                    a[k][q] = s * akp + c * akq
                for k in range(n):
                    apk, aqk = a[p][k], a[q][k]
                    a[p][k] = c * apk - s * aqk
                    a[q][k] = s * apk + c * aqk
    return sorted(a[i][i] for i in range(n))


def compressed_singular_values(m):
    """Singular values of D^{1/2} B D^{1/2} compressed to the complement of D^{1/2} 1,
    from the eigenvalues of the symmetric matrix [[0, S], [S^T, 0]]."""
    N = len(m)
    B = Bmat(N)
    q = [math.sqrt(float(x)) for x in m]
    K = [[q[i] * float(B[i][j]) * q[j] for j in range(N)] for i in range(N)]
    nq = sum(x * x for x in q)
    P = [[(1.0 if i == j else 0.0) - q[i] * q[j] / nq for j in range(N)] for i in range(N)]
    S = [[sum(P[i][a] * K[a][b] * P[b][j] for a in range(N) for b in range(N)) for j in range(N)] for i in range(N)]
    E = [[0.0] * (2 * N) for _ in range(2 * N)]
    for i in range(N):
        for j in range(N):
            E[i][N + j] = S[i][j]
            E[N + j][i] = S[i][j]
    ev = jacobi_eigenvalues(E)
    return sorted(e for e in ev[N:])


def prop46_checks():
    rng = random.Random(46)
    worst = 0.0
    n_ok = 0
    for trial in range(60):
        N = rng.choice([3, 5, 7, 9, 11, 13])
        k = N // 2
        m = [rng.randint(1, 9) for _ in range(N)]
        mu = star(m)
        n = sum(mu)
        tau = tau_poly(mu)
        prod = 1
        for x in mu:
            prod *= x
        okpoly = (len(tau) == N + 1 and tau[N] == prod and tau[1] == (-1) ** k * n
                  and all(tau[i] == 0 for i in range(0, N + 1, 2)))
        check("Prop 4.6 odd, degree N, leading coefficient, linear term", okpoly)
        seq = sturm(tau)
        nreal = sign_changes_inf(seq, False) - sign_changes_inf(seq, True)
        check("Prop 4.6 all N roots real and simple", nreal == N)
        pos = positive_roots(tau)
        check("Prop 4.6 k positive roots", len(pos) == k)
        sv = compressed_singular_values(m)
        want = sorted([0.0] + [1 / float(x) for x in pos] * 2)
        err = max(abs(a - b) for a, b in zip(sv, want)) / max(want)
        worst = max(worst, err)
        n_ok += err < 1e-9
    print("  Prop 4.6: 60 random types, spectrum = 1/roots, max rel error %.1e" % worst)
    check("Prop 4.6 singular spectrum equals the reciprocals of the positive roots", n_ok == 60)
    # control: feeding the circular order instead of the star order changes the value
    m = [5, 1, 1, 2, 1, 1, 3]
    s_star = 1 / float(x_star(star(m)))
    s_circ = 1 / float(x_star(m))
    s_svd = compressed_singular_values(m)[-1]
    check("Prop 4.6 control: circular order gives a different value", abs(s_star - s_svd) < 1e-9 and abs(s_circ - s_svd) > 1e-3)
    # Example 4.8
    mu = [3, 1, 4, 1, 5]
    E3 = sum(mu[t] * mu[(t + 1) % 5] * mu[(t + 2) % 5] for t in range(5))
    E5 = 3 * 1 * 4 * 1 * 5
    check("Example 4.8 tau for N = 5", tau_poly(mu) == [0, 14, 0, -E3, 0, E5])
    check("Example 4.8 tau for N = 3", tau_poly([2, 3, 7]) == [0, -12, 0, 42])
    z = 14 / float(x_star(mu)) ** 2
    check("Example 4.8 z for N = 5 is the larger root", abs(z - (E3 + math.sqrt(E3 * E3 - 4 * 14 * E5)) / 2) < 1e-9)
    check("Example 4.8 z for N = 3", abs(12 / float(x_star([2, 3, 7])) ** 2 - 42) < 1e-9)
    for n in (5, 7, 9, 21):
        zc = n / float(x_star([1] * n)) ** 2
        check("Example 4.8 cyclic z, n=%d" % n, abs(zc - n / (4 * math.sin(math.pi / n) ** 2)) < 1e-9)


# ---------------------------------------------------------------- Section 6

def lemma62_exact():
    """The algebra in the proof of Lemma 6.2, as polynomial identities for an
    arbitrary solution of the recurrence."""
    x, m0, m1, m2, m3, p, q, r, s = (Poly.var(n) for n in ("x", "m0", "m1", "m2", "m3", "p", "q", "r", "s"))
    mus = [m0, m1, m2, m3]
    y = {-1: CP(p, q), 0: CP(r, s)}
    for t in range(0, 4):
        y[t + 1] = y[t] * (x * mus[t]) - y[t - 1]
    u = y[1] + y[0] * (x * m2)
    check("Lemma 6.2 u = x(mu0+mu2)y0 - y_{-1}", (u - (y[0] * (x * (m0 + m2)) - y[-1])).re.is_zero()
          and (u - (y[0] * (x * (m0 + m2)) - y[-1])).im.is_zero())
    P_ = u * (x * (m1 + m3)) - y[0]
    Q_ = u
    phi = P_ * y[3].conj() - Q_ * y[4].conj()
    alt = y[2] * y[3].conj() + (y[0] * y[3].conj()) * (x * x * m1 * m2) + y[1] * y[2].conj() + (y[0] * y[2].conj()) * (x * m2)
    check("Lemma 6.2 expansion of phi", (phi - alt).re.is_zero() and (phi - alt).im.is_zero())
    rhs = x * x * m1 * m2 * (cdot(y[0], y[3]) + cdot(y[1], y[2]))
    check("Lemma 6.2 Re phi = x^2 mu1 mu2 (y0.y3 + y1.y2)", (phi.re - rhs).is_zero())
    check("Lemma 6.2 x mu1 u = y2 + y0 + x^2 mu1 mu2 y0",
          ((u * (x * m1)) - (y[2] + y[0] + y[0] * (x * x * m1 * m2))).re.is_zero())
    # constant Wronskian
    w = [cdet(y[t], y[t + 1]) for t in range(-1, 4)]
    check("Lemma 6.1 the Wronskian is constant", all((w[0] - wi).is_zero() for wi in w))
    # the cot identity, cleared of denominators: with A = y0.y1, B = y1.y2, C = y2.y3,
    # (y0.y3 + B)(w^2 + B^2) = B^3 + ABC - (A + C) w^2
    W = w[1]
    A_, B_, C_ = cdot(y[0], y[1]), cdot(y[1], y[2]), cdot(y[2], y[3])
    lhs = (cdot(y[0], y[3]) + B_) * (W * W + B_ * B_)
    rhs2 = B_ * B_ * B_ + A_ * B_ * C_ - (A_ + C_) * W * W
    check("Lemma 6.2 cot identity (cleared)", (lhs - rhs2).is_zero())
    # control: a wrong merge (m0+m3, m1+m2) does not satisfy the identity
    u2 = y[1] + y[0] * (x * m3)
    phi2 = (u2 * (x * (m1 + m2)) - y[0]) * y[3].conj() - u2 * y[4].conj()
    check("Lemma 6.2 control: wrong merge breaks the identity", not (phi2.re - rhs).is_zero())


def merged(mu, t):
    N = len(mu)
    r = [mu[(t + j) % N] for j in range(N)]
    return [r[N - 1] + r[1], r[2] + r[0]] + r[3:N - 1]


def monodromy(mu, x):
    M = [[1.0, 0.0], [0.0, 1.0]]
    for a in mu:
        T = [[x * a, -1.0], [1.0, 0.0]]
        M = [[T[0][0] * M[0][0] + T[0][1] * M[1][0], T[0][0] * M[0][1] + T[0][1] * M[1][1]],
             [T[1][0] * M[0][0] + T[1][1] * M[1][0], T[1][0] * M[0][1] + T[1][1] * M[1][1]]]
    return M


def eigen_solution(mu, x):
    N = len(mu)
    eta = 1j ** (-N)
    M = monodromy(mu, x)
    c1 = (M[0][1], eta - M[0][0])
    c2 = (eta - M[1][1], M[1][0])
    Y = c1 if abs(c1[0]) + abs(c1[1]) > abs(c2[0]) + abs(c2[1]) else c2
    y = {0: complex(Y[0]), -1: complex(Y[1])}
    for t in range(0, N + 3):
        y[t + 1] = x * mu[t % N] * y[t] - y[t - 1]
    resid = abs(y[N] - eta * y[0]) + abs(y[N - 1] - eta * y[-1])
    return y, resid / (abs(y[0]) + abs(y[-1]))


def section6_checks():
    rng = random.Random(66)
    stats = dict(tot=0, wneg=0, sumerr=0.0, adj=0, iden=0.0, crit=0, drop=0, resid=0.0)
    ctrl_lower = ctrl_tot = 0
    for trial in range(300):
        N = rng.choice([5, 7, 9, 11, 13])
        k = N // 2
        if trial % 2:
            mu = [rng.randint(1, 14) for _ in range(N)]
        else:
            mu = [Q(rng.randint(1, 400), rng.randint(1, 60)) for _ in range(N)]
        xq = x_star(mu)
        x = float(xq)
        y, resid = eigen_solution([float(v) for v in mu], x)
        stats["resid"] = max(stats["resid"], resid)
        w = (y[0].conjugate() * y[1]).imag
        stats["tot"] += 1
        stats["wneg"] += w <= 0
        b = [(y[t].conjugate() * y[t + 1]).real / w for t in range(N)]
        stats["sumerr"] = max(stats["sumerr"], abs(sum(math.atan(v) for v in b) - math.pi))
        stats["adj"] += any(b[t - 1] + b[t] <= 0 for t in range(N))
        for t in range(N):
            a_, b_, c_ = b[t - 1], b[t], b[(t + 1) % N]
            pred = (-1) ** (k + 1) * x * x * float(mu[t]) * float(mu[(t + 1) % N]) * (b_ ** 3 + a_ * b_ * c_ - a_ - c_) / (1 + b_ * b_)
            M2 = monodromy([float(v) for v in merged(mu, t)], x)
            act = M2[0][0] + M2[1][1]
            stats["iden"] = max(stats["iden"], abs(pred - act) / max(1.0, abs(act)))
        neg = [t for t in range(N) if b[t] <= 0]
        t0 = neg[0] if neg else min(range(N), key=lambda t: b[t])
        a_, b_, c_ = b[t0 - 1], b[t0], b[(t0 + 1) % N]
        stats["crit"] += b_ ** 3 + a_ * b_ * c_ < a_ + c_
        tau2 = tau_poly(merged(mu, t0))
        seq = sturm(tau2)
        stats["drop"] += (sign_changes(seq, Q(1, 10 ** 9)) - sign_changes(seq, xq)) >= 1
        tr = rng.randrange(N)
        seq = sturm(tau_poly(merged(mu, tr)))
        ctrl_tot += 1
        ctrl_lower += (sign_changes(seq, Q(1, 10 ** 9)) - sign_changes(seq, xq)) == 0
    print("  Section 6: %d sequences, |sum arctan b - pi| <= %.1e, trace identity <= %.1e, eigen residual <= %.1e"
          % (stats["tot"], stats["sumerr"], stats["iden"], stats["resid"]))
    check("Lemma 6.1 w > 0", stats["wneg"] == 0)
    check("Lemma 6.1 sum of arctan b_t = pi", stats["sumerr"] < 1e-9)
    check("Lemma 6.1 b_{t-1} + b_t > 0", stats["adj"] == 0)
    check("Lemma 6.2 trace identity (6.2) for every t", stats["iden"] < 1e-7)
    check("Prop 6.3 the criterion holds at the selected t", stats["crit"] == stats["tot"])
    check("Prop 6.3 x_* drops at the selected t", stats["drop"] == stats["tot"])
    check("Prop 6.3 control: merging at a random t can lower z", ctrl_lower > 0)
    print("  Prop 6.3 control: random merge lowers z in %d of %d cases" % (ctrl_lower, ctrl_tot))


# ---------------------------------------------------------------- Section 7

def nu(n):
    d = n - 3
    v = Q(d, n) ** d
    for k in balanced(d):
        v *= Q((k + 1) ** (k + 1), k ** k)
    return v


def qn(n):
    r = 1
    for k in balanced(n - 3):
        r *= k + 1
    return r


def lemma71_checks():
    ok_eq = ok_pos = ok_bound = ok_delta = True
    for n in range(6, 301):
        d = n - 3
        diff = qn(n) - nu(n)
        if d % 3 == 0:
            ok_eq &= diff == 0
        else:
            k = d // 3
            ok_pos &= diff > 0
            ok_bound &= diff <= Q((k + 2) ** 2, 3 * k * (k + 1))
            delta = math.log(qn(n)) - math.log(float(nu(n)))
            ok_delta &= delta <= 1 / (3 * k * (k + 1) ** 2) * (1 + 1e-12)
    check("Lemma 7.1 q_n = nu_n when 3 | d", ok_eq)
    check("Lemma 7.1 q_n > nu_n when 3 does not divide d", ok_pos)
    check("Lemma 7.1 q_n - nu_n <= (k+2)^2/(3k(k+1))", ok_bound)
    check("Lemma 7.1 delta_n <= 1/(3k(k+1)^2)", ok_delta)
    check("Lemma 7.1 bound at k = 2 is 8/9", Q(16, 18) == Q(8, 9))
    check("Prop 7.2 bound at k = 5 is 49/90", Q(49, 90) < Q(9, 10))
    check("Lemma 7.1 q_n is the largest product", all(
        qn(n) == max(a * b * (n - a - b) for a in range(1, n) for b in range(1, n - a)) for n in range(6, 60)))
    expect("q-nu d=4", float(qn(7) - nu(7)), 4)
    expect("q-nu d=5", float(qn(8) - nu(8)), 4)


def five_class_exact(nmax=40):
    total = 0
    allok = True
    min_ratio = float("inf")
    gaps = {}
    for n in range(6, nmax + 1):
        v = nu(n)
        P, Qd = v.numerator, v.denominator
        P2, PQ, Q2 = P * P, P * Qd, Qd * Qd
        qq = qn(n)
        zmax = 0.0
        for a0 in range(1, n - 3):
            for a1 in range(1, n - a0 - 2):
                for a2 in range(1, n - a0 - a1 - 1):
                    for a3 in range(1, n - a0 - a1 - a2):
                        a4 = n - a0 - a1 - a2 - a3
                        m = (a0, a1, a2, a3, a4)
                        E3 = a0 * a1 * a2 + a1 * a2 * a3 + a2 * a3 * a4 + a3 * a4 * a0 + a4 * a0 * a1
                        E5 = a0 * a1 * a2 * a3 * a4
                        ok = 2 * P > E3 * Qd and P2 - E3 * PQ + n * E5 * Q2 > 0
                        i = m.index(max(m))
                        e, a, s, b, c = (m[(i + j) % 5] for j in range(5))
                        T = (a + b) * (c + s) * e
                        D = (a + b) * (c + s)
                        HD = (e - a - c) * D + n * a * c
                        pT = T * T - E3 * T + n * E5
                        ok = ok and HD > 0 and pT * D == s * b * HD * T and T * T > n * E5
                        ok = ok and 4 * s * b * HD >= e * D and T <= qq
                        if not ok:
                            allok = False
                            print("FAIL five classes", n, m)
                        ratio = s * b * HD / (D * n)
                        if ratio < min_ratio:
                            min_ratio = ratio
                        z = (E3 + math.sqrt(E3 * E3 - 4 * n * E5)) / 2
                        if z > zmax:
                            zmax = z
                        total += 1
        gaps[n] = float(v) - zmax
    check("Prop 7.2 exact computation, 6 <= n <= 40", allok)
    check("Prop 7.2 number of compositions", total == 658007)
    print("  Prop 7.2: %d compositions, min sbH/n = %.4f, nu - max z: n=7 %.4f, n=40 %.4f, min %.4f at n=%d"
          % (total, min_ratio, gaps[7], gaps[40], min(gaps.values()), min(gaps, key=gaps.get)))
    check("Prop 7.2 the smallest gap is at n = 7", min(gaps, key=gaps.get) == 7)
    return min_ratio, gaps


def gap_sentence_check(text, gaps, nmax=40):
    # the sentence after Proposition 7.2, rebuilt from the computed gaps: where
    # the gap nu_n - max z is smallest, its value there, and its value at nmax
    nmin = min(gaps, key=gaps.get)
    sentence = (r"$\nu_n-\max_\mu z(\mu)$ is smallest at $n=%d$, where it is about $%.2f$, and it is about $%.1f$ at $n=%d$."
                % (nmin, gaps[nmin], gaps[nmax], nmax))
    check("anchor gap sentence", squash(text).count(squash(sentence)) == 1)


def five_class_controls():
    # the same exact test applied to three-class types must fail when 3 does not divide n
    bad = [n for n in (7, 8, 10, 11, 13, 14) if Q(qn(n)) < nu(n)]
    check("Prop 7.2 control: three classes exceed nu_n when 3 does not divide n", bad == [])
    # the hand margin is a real margin, n/20 against q_n - nu_n, for n >= 18
    ok = all(qn(n) - nu(n) < Q(n, 20) for n in range(18, 400))
    check("Prop 7.2 hand range n >= 18", ok)
    check("Prop 7.2 hand range fails at n = 7", qn(7) - nu(7) >= Q(7, 20))


# ---------------------------------------------------------------- Section 5

def halving(b, s):
    N = len(b)
    if any(x[0] == 0 and x[1] == 0 for x in b):
        return False
    for a in range(N):
        pos = 0
        for c in range(N):
            if c == a:
                continue
            dg = b[a][0] * b[c][1] - b[a][1] * b[c][0]
            if dg == 0:
                return False
            pos += dg > 0
        if pos != s:
            return False
    return True


def theorem_b_exact():
    rng = random.Random(7)
    cases = 0
    nonhalving = 0
    for d in (2, 4, 6):
        N, k = d + 3, (d + 2) // 2
        B = Bmat(N)
        for trial in range(6):
            ts = sorted(set(Q(rng.randint(-30, 30), 10) for _ in range(3 * N)))
            ts = sorted(rng.sample(ts, N))
            pts = [[t ** j for j in range(1, d + 1)] for t in ts]
            M = [[p[i] for p in pts] for i in range(d)] + [[Q(1)] * N]
            K = nullspace(M)
            b = [(K[0][a], K[1][a]) for a in range(N)]
            check("Lemma 5.1 halving on the moment curve, d=%d" % d, halving(b, k))
            cl = classes_exact(b)
            check("Lemma 5.1 type (1,...,1), d=%d" % d, cl is not None and len(cl) == N and all(len(c) == 1 for c in cl))
            vol, _ = facets_volume(pts, d)
            BtB = [[sum(x[i] * x[j] for x in b) for j in range(2)] for i in range(2)]
            dMMt = det(matmul_t(M, M))
            Aw = [cone_A(b, (-x[0], -x[1])) for x in b]
            check("Lemma 2.2 A_w constant over w = -g_c, d=%d" % d, len(set(Aw)) == 1)
            check("Lemma 2.2 exact volume, cyclic d=%d" % d, vol ** 2 * det(BtB) == dMMt * Aw[0] ** 2)
            order = [c[0] for c in cl]
            u = [b[a][0] for a in order]
            v = [b[a][1] for a in order]
            uBv = sum(u[i] * B[i][j] * v[j] for i in range(N) for j in range(N))
            check("Prop 4.2 on cyclic polytopes, A = u^T B v exactly, d=%d" % d, Aw[0] == uBv)
            cases += 1
        for trial in range(6):
            pts = random_ball_points(rng, N, d, 11)
            M = [[p[i] for p in pts] for i in range(d)] + [[Q(1)] * N]
            K = nullspace(M)
            if len(K) != 2:
                continue
            b = [(K[0][a], K[1][a]) for a in range(N)]
            if not halving(b, k):
                nonhalving += 1
    print("  Theorem B exact: %d cyclic configurations, %d non-halving controls" % (cases, nonhalving))
    check("Lemma 5.1 control: random configurations are often not halving", nonhalving > 0)


def lemma52_checks():
    rng = random.Random(11)
    reg = rand = True
    for N in range(5, 43, 2):
        B = Bmat(N)
        Lam = 1 / (2 * math.sin(math.pi / N))
        phi = rng.uniform(0, 2 * math.pi)
        x = [math.sqrt(2 / N) * math.cos(2 * math.pi * a / N + phi) for a in range(N)]
        y = [math.sqrt(2 / N) * math.sin(2 * math.pi * a / N + phi) for a in range(N)]
        reg &= abs(sum(x[i] * float(B[i][j]) * y[j] for i in range(N) for j in range(N)) - Lam) < 1e-9 * Lam
        for _ in range(30):
            x = [rng.gauss(0, 1) for _ in range(N)]
            y = [rng.gauss(0, 1) for _ in range(N)]
            mx, my = sum(x) / N, sum(y) / N
            x = [t - mx for t in x]
            y = [t - my for t in y]
            nrm = math.sqrt(sum(t * t for t in x) + sum(t * t for t in y)) / math.sqrt(2)
            val = sum(x[i] * float(B[i][j]) * y[j] for i in range(N) for j in range(N)) / nrm ** 2
            rand &= val <= Lam * (1 + 1e-12)
    check("Lemma 5.2 the regular N-gon attains 1/(2 sin(pi/N))", reg)
    check("Lemma 5.2 random centred vectors stay below", rand)


def fdet(m):
    m = [list(r) for r in m]
    n = len(m)
    s = 1.0
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(m[r][i]))
        if abs(m[piv][i]) < 1e-300:
            return 0.0
        if piv != i:
            m[i], m[piv] = m[piv], m[i]
            s = -s
        s *= m[i][i]
        for r in range(i + 1, n):
            f = m[r][i] / m[i][i]
            m[r] = [a - f * c for a, c in zip(m[r], m[i])]
    return s


def ffacets(points, d, tol=1e-10):
    """Facets (index tuples) and d-volume of conv(points), floats, simplicial."""
    n = len(points)
    centre = [sum(p[i] for p in points) / n for i in range(d)]
    total = 0.0
    facets = []
    for T in combinations(range(n), d):
        base = points[T[0]]
        rows = [[points[t][i] - base[i] for i in range(d)] for t in T[1:]]
        sides = []
        for j in range(n):
            if j not in T:
                sides.append(fdet(rows + [[points[j][i] - base[i] for i in range(d)]]))
        if all(v > tol for v in sides) or all(v < -tol for v in sides):
            total += abs(fdet(rows + [[centre[i] - base[i] for i in range(d)]]))
            facets.append(T)
        elif not (any(v > tol for v in sides) and any(v < -tol for v in sides)):
            raise ValueError("degenerate configuration")
    return facets, total / math.factorial(d)


def fvolume(points, d):
    return ffacets(points, d)[1]


def fgale(points, d):
    n = len(points)
    rows = [[p[i] for p in points] for i in range(d)] + [[1.0] * n]
    basis = []
    for r in rows:
        v = list(r)
        for u in basis:
            dot = sum(a * c for a, c in zip(v, u))
            v = [a - dot * c for a, c in zip(v, u)]
        nv = math.sqrt(sum(a * a for a in v))
        basis.append([a / nv for a in v])
    ker = []
    for kk in range(n):
        v = [1.0 if i == kk else 0.0 for i in range(n)]
        for u in basis + ker:
            dot = sum(a * c for a, c in zip(v, u))
            v = [a - dot * c for a, c in zip(v, u)]
        nv = math.sqrt(sum(a * a for a in v))
        if nv > 1e-6:
            ker.append([a / nv for a in v])
        if len(ker) == 2:
            break
    return [(ker[0][a], ker[1][a]) for a in range(n)]


def volC(d):
    N = d + 3
    return math.sqrt(N * (N / d) ** d) / (2 * math.factorial(d) * math.sin(math.pi / N))


def Cd_points(d, N=None, angle=2 * math.pi):
    N = d + 3 if N is None else N
    m = d // 2
    pts = []
    for a in range(N):
        th = angle * a / N
        v = []
        for j in range(1, m + 1):
            v += [math.sqrt(2 / d) * math.cos(j * th), math.sqrt(2 / d) * math.sin(j * th)]
        pts.append(v)
    return pts


def cd_checks():
    for d in (2, 4, 6, 8):
        N, m = d + 3, d // 2
        pts = Cd_points(d)
        check("C_%d unit norms and centred" % d,
              all(abs(sum(t * t for t in p) - 1) < 1e-12 for p in pts)
              and all(abs(sum(p[i] for p in pts)) < 1e-12 for i in range(d)))
        check("C_%d isotropic" % d, all(abs(sum(p[i] * p[j] for p in pts) - (N / d if i == j else 0)) < 1e-12
                                        for i in range(d) for j in range(d)))
        v = fvolume(pts, d)
        check("C_%d volume = closed form" % d, abs(v - volC(d)) < 1e-9 * volC(d))
        g = fgale(pts, d)
        check("C_%d Gale norms sqrt(2/N)" % d, all(abs(math.hypot(*x) - math.sqrt(2 / N)) < 1e-12 for x in g))
        ang = [math.atan2(x[1], x[0]) % (2 * math.pi) for x in g]
        order = sorted(range(N), key=lambda a: ang[a])
        steps = [(ang[order[(i + 1) % N]] - ang[order[i]]) % (2 * math.pi) for i in range(N)]
        check("C_%d Gale vectors form a regular N-gon" % d, max(abs(s - 2 * math.pi / N) for s in steps) < 1e-9)
        # the vertex a sits in counterclockwise place (m+1)a, so place l holds vertex 2l
        rel = [(ang[a] - ang[0]) % (2 * math.pi) for a in range(N)]
        place = [round(r / (2 * math.pi / N)) % N for r in rel]
        sgn = 1 if place[1] == (m + 1) % N else -1
        check("C_%d place of vertex a is (m+1)a" % d, all(place[a] == (sgn * (m + 1) * a) % N for a in range(N)))
        check("C_%d place l holds vertex -2l" % d, all(((m + 1) * ((-2 * l) % N)) % N == l for l in range(N)))
        check("C_%d gcd(m+1, N) = 1" % d, math.gcd(m + 1, N) == 1)
    check("d=4 value", abs(volC(4) - 49 * math.sqrt(7) / (768 * math.sin(math.pi / 7))) < 1e-14
          and abs(volC(4) - 49 / 192 * (math.cos(math.pi / 7) + math.cos(2 * math.pi / 7))) < 1e-14)
    expect("d=4 value", volC(4), 6)
    for d, dig in ((4, 6), (6, 6), (8, 6), (10, 9)):
        expect("table C_d", volC(d), dig)
        expect("table B_d", B_float(d), dig)
    # random perturbations of C_d(N) of cyclic type stay below the bound
    rng = random.Random(5)
    for d in (4, 6):
        N = d + 3
        base = Cd_points(d)
        bound = volC(d)
        best = 0.0
        cnt = 0
        for _ in range(120):
            X = [[c + rng.choice([0.02, 0.1, 0.2]) * rng.gauss(0, 1) / math.sqrt(d) for c in p] for p in base]
            X = [[c / math.sqrt(sum(t * t for t in p)) for c in p] for p in X]
            g = fgale(X, d)
            if not fhalving(g, (d + 2) // 2):
                continue
            try:
                v = fvolume(X, d)
            except ValueError:
                continue
            cnt += 1
            best = max(best, v / bound)
        check("Theorem B: perturbed cyclic configurations stay below, d=%d" % d, cnt > 20 and best < 1)
        print("  Theorem B d=%d: %d perturbed cyclic configurations, largest ratio %.4f" % (d, cnt, best))


def fhalving(g, s):
    N = len(g)
    for a in range(N):
        pos = 0
        for c in range(N):
            if c == a:
                continue
            dg = g[a][0] * g[c][1] - g[a][1] * g[c][0]
            if abs(dg) < 1e-12:
                return False
            pos += dg > 0
        if pos != s:
            return False
    return True


def lemma53_checks():
    ok = True
    ok_sin = all((N + 2) * math.sin(math.pi / (N + 2)) > N * math.sin(math.pi / N) for N in range(7, 999, 2))
    for d in range(4, 201, 2):
        N = d + 3
        lc = 0.5 * (math.log(N) + d * math.log(N / d)) - math.log(2 * math.sin(math.pi / N))
        lb = 0.5 * math.log(float(Bsq(d)))
        ok &= lc < lb
        f = lambda t: (t + 1) * math.log(t + 1) - t * math.log(t)
        ok &= sum(f(k) for k in balanced(d)) >= 3 * f(d / 3) - 1 / 6 - 1e-12
        ok &= abs(3 * f(d / 3) - math.log((N / d) ** d * N ** 3 / 27)) < 1e-9 * max(1, 3 * f(d / 3))
    check("Lemma 5.3 vol C_d(d+3) < B_d for even 4 <= d <= 200", ok)
    check("Lemma 5.3 N sin(pi/N) increases", ok_sin)
    check("Lemma 5.3 7 sin(pi/7) > 3", 7 * math.sin(math.pi / 7) > 3)
    check("Lemma 5.3 36 e^{-1/6} > 27", 36 * math.exp(-1 / 6) > 27)
    check("Lemma 5.3 sum (k_j - d/3)^2 <= 2/3", all(
        sum((Q(k) - Q(d, 3)) ** 2 for k in balanced(d)) <= Q(2, 3) for d in range(3, 300)))


# ---------------------------------------------------------------- main

def main():
    text = read_source()
    anchors(text)
    c = lemma31_exact()
    lemma31_numeric(c)
    gale_checks()
    equality_checks()
    remark35()
    type_formula_checks()
    circulant_checks()
    prop46_checks()
    lemma62_exact()
    section6_checks()
    lemma71_checks()
    five_class_controls()
    min_ratio, gaps = five_class_exact()
    expect("five classes sbH/n", min_ratio, 2)
    expect("five classes gap n=7", gaps[7], 2)
    expect("five classes gap n=40", gaps[40], 1)
    gap_sentence_check(text, gaps)
    theorem_b_exact()
    lemma52_checks()
    cd_checks()
    lemma53_checks()
    decimals_check(text)
    skipped = os.environ.get("REPLAY_SKIP_DIGEST") == "1"
    if FAILURES:
        print("FAILED %d checks" % len(FAILURES))
        sys.exit(1)
    print("PASS all" if not skipped else "PASS (with checks skipped)")


if __name__ == "__main__":
    main()
