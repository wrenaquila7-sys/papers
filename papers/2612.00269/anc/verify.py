"""Scalar verification for An explicit threshold for two primes and four powers of two."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import sys

# Isolated mode drops the script directory. Add the bundled modules explicitly.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from intervals import LOG2, PI, box, fixed, ln, sqrt
from design import A, B, SAME, arithmetic_checks, order_sum, facet_scalars
from series import verify_series

TEN = ln(10)
RATE = Q(67, 200)
CF = 10**44
CW = 10**48
CSV = 10**18
ZMIN = Q(".1665")


class Checks:
    def __init__(self, details):
        self.details = details
        self.counts = Counter()
        self.locator = None

    def at(self, locator):
        self.locator = locator

    def record(self, tag, note, ok):
        if self.locator is None:
            raise ValueError("missing equation locator")
        if not ok:
            raise ArithmeticError(f"{self.locator}  {tag}: {note}")
        self.counts[tag] += 1
        if self.details:
            print(f"  {self.locator:18s} {tag:11s} {note}")

    def lt(self, tag, note, x, y):
        self.record(tag, note, box(x).hi < box(y).lo)

    def le(self, tag, note, x, y):
        self.record(tag, note, box(x).hi <= box(y).lo)

    def eq(self, tag, note, x, y):
        self.record(tag, note, x == y)

    def negligible(self, tag, note, log_x, places=30):
        """Use a strict rational upper bound for exp(log_x), even at huge scale."""
        self.lt(tag, note, log_x, -places*TEN)
        return Q(1, 10**places)


def show(label, x, places):
    b = box(x)
    print(f"  {label}: [{fixed(b.lo, places, False)}, {fixed(b.hi, places, True)}]")


def constants(ck):
    ck.at("(1.2), (3.1)")
    ck.lt("elementary", "Machin enclosure", PI, Q(22, 7))
    ck.lt("elementary", "e upper bound", 1, ln(Q("2.719")))
    ck.lt("elementary", "e lower bound", ln(Q(8, 3)), 1)
    ck.lt("elementary", "log 2 lower", Q(".693"), LOG2)
    ck.lt("elementary", "log 2 upper", LOG2, Q(".694"))
    ck.at("(5.1)")
    harmonic = sum(Q(1, n) for n in range(1, 101))
    ck.lt("order", "Euler constant via H_100-log 100", harmonic-ln(100), ln(Q("1.8")))
    logx = ln(100**3)
    # Log of the product bound divided by log Y; both correction factors decrease.
    rslog = ln(Q("1.5")*Q("1.8")) + ln(1+1/(2*logx**2)) + 2*100**2/((100**3-2)*logx)
    ck.lt("order", "Rosser-Schoenfeld product at Y=100", rslog, ln(3))
    ck.le("order", "product theorem range", 286, 100**3)

    ck.at("(3.1)")
    ck.lt("zero", "Dirichlet series integral plus initial terms", 4+2, 10)
    ck.lt("zero", "unit window, at q=1 and |b|=0 after removing common log",
          ln(3)+29, 39*LOG2+40*ln(8))
    ck.at("(3.3)")
    ck.lt("zero", "Gaussian prefactor", 2*Q("2.719")*sqrt(PI), 10)
    # For j>=2 bound exp(-j^2) by exp(-2j) < (3/8)^(2j).
    y = Q(3, 8)**2
    gaussian_series = 2+3*Q(3, 8)+y**2*(4/(1-y)+y/(1-y)**2)
    ck.lt("zero", "Gaussian weighted row series", gaussian_series, 4)
    ck.lt("zero", "Gram operator constant", 10*80*4, 10**4)
    ck.at("(3.2)")
    ck.le("zero", "smoothed Perron H(1) Taylor remainder, |1/Y|<=1",
          (1+Q(1, 4))**2-1, 1)
    ck.lt("zero", "sinh(x)/x-1 <= x^2/4, x<=1",
          Q(1, 6)/(1-Q(1, 20)), Q(1, 4))
    ck.at("(3.3)")
    ck.lt("zero", "unit count in a shell of length 2U", 4*40, 200)
    ck.lt("zero", "dyadic reciprocal-square series with J>=5",
          800*(2+4*LOG2/5+6*LOG2**2/25), 10**4)
    ck.lt("zero", "four terms of the moving-window variance",
          4*((10**4*800+2*16*10**8)*8**2+(2*10**4)**2), 10**14)
    ck.at("(3.5)")
    ck.lt("zero", "clipped windows per character", 4*10**14+3*8*10**12, 10**16)
    ck.lt("zero", "reference change and nonunit classes",
          2*10**16+2*3*16+3*4, CSV)
    ck.at("(3.6)")
    ck.lt("zero", "level decomposition", 2*128, 1024)

    ck.at("(4.1)")
    ck.lt("arcs", "Gamma and zero prefactor after angle change",
          80*sqrt(2*PI)*32*sqrt(1+2*PI)+30, 10**5)
    ck.lt("arcs", "geometric sum with logarithmic factor, log(32q/d)>=log(32)",
          8+24/ln(32), 32)
    ck.at("(4.1)-(4.2)")
    deriv = 3*Q("2.719")*sum(comb(3, j)*8**j*factorial(3-j) for j in range(4))
    ck.lt("arcs", "cutoff transform: three derivatives and 1+|u|",
          8*deriv/(2*PI)**3, 10**6)
    ck.at("(4.2)")
    ck.lt("arcs", "Plancherel strips coefficient", Q(6, 5)*sqrt(4), 4)
    ck.lt("arcs", "translate Fourier norm", 3*Q(2, 3), 4)
    ck.lt("arcs", "distinct denominator charge", Q(1, 3)+1+3, 5)
    ck.eq("arcs", "weighted orthogonality and integration", 4*16*5, 320)
    ck.lt("arcs", "sum of squares of local coefficients",
          1+2*(1+3*Q(1, 25))/4, 2)
    ck.at("(4.3)")
    ck.lt("arcs", "six small primes in q/phi(q)",
          Q(2*3*5*7*11*13, 1*2*4*6*10*12), 6)
    ck.eq("arcs", "local factors on sum and difference coefficients", Q(8, 3)*Q(3, 4), 2)
    ck.at("(4.4)")
    ck.eq("arcs", "diagonal factor at three", 1+Q(1, 2)*(1+3*Q(1, 25)), Q(3, 2)*SAME)
    ck.eq("arcs", "cost of inserting the prime three in G", 1+Q(1, 2), Q(3, 2))
    ck.at("(4.3)")
    ck.lt("arcs", "all remaining primes in q/phi(q)", Q(17, 16)**8, 17)
    ck.lt("arcs", "divisors below prime 17", 1/(1-sqrt(sqrt(Q(1, 2))))**2, 40)
    ck.le("arcs", "Ramanujan tail integral", 36*(1+Q(4, 3)), 108)
    ck.lt("arcs", "tail after both 3-components and P/3",
          (2*108*40**6)**4*2*3**3, (10**13)**4)
    ck.lt("arcs", "singular coefficient envelope", 2*2*SAME*3, 30)
    ck.lt("arcs", "arc completion coefficient", 2*3, 20)

    ck.at("(5.2)-(5.3)")
    ck.eq("order", "period price from the absolute weighted design mass", 2*20, 40)
    ck.eq("order", "maximum finite-period log coefficient", max(6*k+6 for k in (2, 3, 4)), 30)
    ck.at("(5.4)")
    ck.lt("sieve", "absolute Euler mass", ln(Q(3, 2))+Q(9, 4), ln(15))
    ck.lt("sieve", "logarithmic Euler moment", 15*(LOG2/2+6*(1+LOG2)), 165)
    ck.lt("sieve", "harmonic convolution error", 15+165, 200)
    ck.lt("sieve", "twin-product lower conversion", 1, 2*Q(".6601618158"))
    ck.at("(7.3)")
    ck.lt("sieve", "twin-product lower endpoint used for the margins",
          Q(".6601"), Q(".6601618158"))
    ck.at("(5.4)")
    ck.lt("sieve", "twin-product upper conversion", Q(".6601618159"), Q(".660162"))
    ck.lt("sieve", "normalized total multiplier", Q("4.005")+Q("0.000001"), Q("4.006"))

    ck.at("(6.2)")
    ck.lt("window", "distortion constant", ln(6456)+2*(12*PI+7), ln(CF))
    ck.lt("window", "odd-step allowance", 6+RATE*LOG2, 7)
    ck.at("(6.3)")
    ck.lt("window", "Fejer convolution amplitude", (PI**2/4)**2, 7)
    ck.lt("window", "zero-mode constant", ln(7*CF)+RATE*LOG2, ln(CW))
    ck.at("(6.5)")
    ck.lt("window", "divisor shell for p<=1024", Q(16, 15)**10, 2)
    ck.at("(6.4)")
    ck.eq("window", "squared large-prime cost", 2*(1/Q(".01")), 200)
    ck.lt("window", "at most four completed groups", 1, 5*Q(".23"))
    ck.eq("window", "maximum group exponent", Q(".23")+Q(".01"), Q(".24"))
    ck.eq("window", "color moment for tau^10", 2**10, 1024)
    ck.lt("window", "weighted lift prefactor", 7*sqrt(6)*2**100*sqrt(CF), 10**54)
    ck.lt("window", "weighted lift including ell and binary logarithm", 4*10**54, 10**60)
    ck.eq("window", "row exponent", (3*RATE-1)/2, Q(".0025"))
    ck.at("(6.8)")
    ck.lt("window", "two largest endpoints clear minimum", ZMIN, Q(".6670")*2/8)
    ck.at("(6.3)")
    ck.le("window", "sum of absolute facet slopes used for displacement", 4*4, 24)
    ck.at("(6.8)")
    ck.eq("window", "two small endpoints ceiling", 2*ZMIN, Q(".333"))
    ck.lt("boxes", "rectangle count", 64*4*2**8, 10**5)
    ck.le("boxes", "subdivisions of grouped product intervals",
          max(k*(s-k) for s in (2, 4, 6, 8) for k in range(1, s)), 64)
    ck.at("(6.6)")
    ck.lt("boxes", "separated multiplier-block constant", max(4, 3*4, 3*2), 30)
    ck.eq("boxes", "reciprocal Type I slot exponent", 1-Q(".3329"), Q(".6671"))
    ck.eq("boxes", "cofactor length divided by the approximant denominator",
          1-Q(".49"), Q(".51"))
    ck.at("(6.7)")
    ck.eq("boxes", "sum of absolute identity multipliers", sum(comb(4, j) for j in range(1, 5)), 15)
    ck.eq("boxes", "cubic and mixed color counts", (8**3, 8**2*2), (512, 128))
    ck.eq("boxes", "two omitted exponents", (511+2-520, 127+2-135), (-7, -6))
    ck.eq("boxes", "omitted polynomial coefficients", 2*15**2, 450)
    ck.at("(6.8)")
    ck.lt("boxes", "long-side mean square constant", 6**2*2, 100)
    ck.eq("boxes", "long-side mean square exponent", 63+2, 65)
    ck.at("(6.6)")
    ck.lt("boxes", "Type I and short-box prefactors",
          4*2**8*(6*2**8 + 6*3*2*30*5), 10**10)
    ck.le("boxes", "Type I log exponent", 8+1+1+1+520, 532)
    ck.at("(6.9)")
    ck.lt("rows", "summed high-row prefactor", 1024*CSV*10**60*10**5, 10**87)
    ck.eq("rows", "high-row log exponent", 5+515+8, 528)
    ck.at("(6.10)")
    ck.lt("rows", "summed low-row prefactor",
          100*36*8*(2*CW+1)*12**2*(10**5)**2, 10**67)
    ck.eq("rows", "low-row log exponent", 65+2+2*135+1+2+16, 356)
    ck.at("(6.1)")
    ck.eq("rows", "signed mass factor after translations", Q(14*16, 2), 112)
    ck.eq("rows", "pointwise squared saving",
          1-2*Q(".6671")+RATE-Q(".00005"), Q(".000750"))
    ck.eq("rows", "low-|S| saving",
          1-Q("1.30")+RATE-Q(".00005"), Q(".03495"))
    arithmetic_checks(ck)


def endpoint(ck, w, period_cap, diagonal_cap, extras_cap):
    """Bounds on the whole ray starting at w; only decreasing majorants enter."""
    w = Q(w)
    t = w+LOG2
    V = 1+t
    logt = ln(t)
    logV = ln(w+2)                  # upper bound for log(1+t)
    root = sqrt(t*LOG2)
    length = (t-root-2*LOG2)/LOG2   # lower bound for L and ell
    print(f"log X = {w}")
    ck.at("(1.1)-(1.2)")
    ck.lt("scale", "extent of the decimal threshold",
          Q("17.35") if w == 40000000 else Q("43.35"), t/TEN/10**6)
    ck.lt("scale", "upper decimal order",
          t/TEN/10**6+Q(1, 10**6), Q("17.45") if w == 40000000 else Q("43.45"))
    ck.at("(5.1)-(5.3)")
    ck.lt("scale", "nonempty ranges and order product", 100, length)
    ck.lt("scale", "log(2N) <= 2 ell", t+LOG2, 2*length)
    ck.lt("scale", "upper log ell via ell<=t/log 2", t/LOG2, 2*V)
    ck.at("(6.3)")
    ck.lt("scale", "four powers fit inside X", 3*LOG2, root)
    ck.at("(1.2), (4.2)")
    ck.lt("scale", "2P<Q", LOG2, 140*logt)
    ck.lt("scale", "translated moduli below sqrt N", ln(3), 80*logt)
    ck.at("(6.5)")
    ck.lt("scale", "P/3 above X^.49", Q(".49")*w, t/2-80*logt-ln(3))
    ck.lt("scale", "arc widths below half a period", LOG2, t/2+60*logt)
    ck.lt("scale", "3Q below X^.51", t/2+60*logt+ln(3), Q(".51")*w)
    ck.lt("scale", "q bounds improve on this ray", 80/t, Q(".01"))

    # Zero formula and progression estimates, using q'<=N^2, Y_0=50N.
    ck.at("(3.2)")
    ck.lt("variance", "Perron cutoff crosses at most one integer",
          ln(Q(24, 100))+Q(2, 300), 0)
    ck.lt("variance", "quadratic Mellin multiplier", Q(4, 300), LOG2)
    ck.lt("variance", "D <= 12t and log Y_0 <= 4t", 3*t+ln(53)+7, 12*t)
    ck.lt("variance", "log Y_0 comparison", t+ln(50), 4*t)
    ck.lt("variance", "two-sided left-line integral",
          2*(5*12*t+2*12*t*4*t+1)/t**2, 10**3)
    ck.lt("variance", "imprimitive prime powers", (2*t/LOG2)*(t+ln(4)), 7*t**2)
    # Includes one endpoint atom, the principal pole displacement, zero residue
    # (4t+1.13+log(6X) or log(2 pi)), left line and imprimitive correction.
    ck.lt("variance", "sharp remainder",
          (t+ln(4))+1+4*t+Q("1.13")+t+ln(4)+1000*t**2+7*t**2, 10**4*t**2)
    ck.at("(3.3)")
    ck.lt("variance", "J(2Y) envelope", 3*t+ln(1024), 8*t)
    ck.at("(3.4)")
    ck.lt("variance", "J(4Y_0) envelope", 3*t+ln(256*202), 12*t)
    ck.lt("variance", "number of shells through Y_0", 1+(t+ln(50))/LOG2, 6*t)
    pnt = 800*12*t+400*(6*t)*12*t+400*(Q(4, 3)*12*t+Q(4, 9)*LOG2)+10**4*t**2
    ck.lt("variance", "cumulative character bound", pnt, 10**6*t**2)
    ck.at("(3.5)")
    ck.lt("variance", "nonunit square after orthogonality", t*t/LOG2, 2*t**2)
    ck.lt("variance", "reference change bounded by 4t", 2*(1+w), 4*t)
    ck.at("(3.6)")
    ck.lt("variance", "number of dyadic levels", 1+w/LOG2, 2*V)

    ck.at("(4.1)-(4.2)")
    ck.lt("sharp", "log factor in smooth convolution", ln(256*2)+Q(3, 2)*t, 3*t)
    ck.lt("sharp", "integral of the convolution envelope",
          4*t+Q(4, 3)*LOG2+Q(8, 9), 10*t)
    ck.lt("sharp", "small-frequency cutoff transform", 8*Q("2.719")*t**8, 10**6*t**32)
    ck.lt("sharp", "smooth prefactor absorption", 2*10**12, t**7)
    ck.at("(4.2)")
    ck.lt("sharp", "nonunit correction per numerator, even omitting sqrt N",
          t*t/LOG2, t**40/2)
    ck.lt("sharp", "integrated error in units t^-39",
          2/t**21+(1+t/2)/t, 4)
    ck.lt("sharp", "number of end-strip integers", ln(3)+8*logt, t)
    # The following bound is for the norm divided by sqrt(N) and multiplied by t^3.
    disc = ck.negligible("sharp", "discrete versus continuous reference",
                          ln(2)+ln(6*V)/2+3*logt-t/2)
    sharpc = sqrt(320)/sqrt(t**33)+4+sqrt(18*V)/t+disc
    ck.lt("sharp", "sharp major norm", sharpc, 100)
    ck.at("(4.3)")
    norm = 100/t**3*(2*sqrt(6*V)+100/t**3)
    completion = 20*V/t**20
    series = ck.negligible("sharp", "nonzero Ramanujan tail",
                            13*TEN-t/8+60*logt)
    arch = ck.negligible("sharp", "cutback displacement",
                          ln(120)+ln(logt)-root)
    unit = ck.negligible("sharp", "one target endpoint", ln(30)+ln(logt)-t)
    ck.lt("sharp", "combined major coefficient error", norm+completion+series+arch+unit,
          Q(1, 10**7))
    ck.lt("sharp", "series-tail logarithmic derivative", 60/t, Q(1, 8))
    ck.lt("sharp", "cutback logarithmic derivative", 2, root*logt)
    ck.lt("sharp", "C2 product applicable to target |j|<=2N", t+LOG2, 2*t**2)

    ck.at("(5.4)")
    ck.lt("sieve", "z floor after taking logs", LOG2, t/4-3*logt)
    ck.lt("sieve", "modulus 3z^2 admissible", ln(3)+t/2, 2*t)
    lead = t/(t/4-3*logt-1-400*Q(".660162"))
    ck.lt("sieve", "leading multiplier", lead, Q("4.005"))
    small = ck.negligible("sieve", "small primes in the shifted slot", 2*logt-3*t/4)
    powers = ck.negligible("sieve", "proper powers in the shifted slot",
                            3*logt-ln(LOG2)-t/2)
    ck.lt("sieve", "residual per shift, in N units", 10**6/t**3+small+powers,
          Q(1, 10**6))

    ck.at("(6.2)")
    ck.lt("digital", "Haar cutback",
          ln(CF)+RATE*(sqrt((w+1)*LOG2)+2*LOG2), Q(".00005")*w)
    ck.lt("digital", "Haar derivative", RATE*LOG2/(2*sqrt((w+1)*LOG2)), Q(".00005"))
    ck.at("(6.3)")
    ck.lt("digital", "upper window length fits ell", sqrt((w+1)*LOG2)+25*LOG2,
          Q(".001")*w)
    ck.lt("digital", "upper-window derivative", LOG2/(2*sqrt((w+1)*LOG2)), Q(".001"))
    mlo = 3*ZMIN*w/LOG2-1
    ck.lt("digital", "lower window length", 28*10**6, mlo)
    ck.lt("digital", "Fejer displacement inside facet allowance", 24*2*PI/mlo,
          Q(".0001")*RATE*LOG2)
    ck.at("(6.4)")
    ck.lt("digital", "one long variable covers the odd divisor",
          Q(".24")*w, Q(".24975")*w-LOG2/2)
    ck.lt("digital", "binary length factors against V^2",
          t/LOG2*(1+w/LOG2), 4*V**2)
    ck.at("(6.5)")
    ck.lt("digital", "shell model below X^.62",
          ln(8)+ln(1+w)+1024*ln(16)+Q(".61")*w, Q(".62")*w)
    ck.lt("digital", "high-|S| implies variance hypothesis", LOG2, Q(".03")*w)
    ck.at("(6.8)")
    ck.lt("digital", "Mobius slot upper bound", t/4, Q(".3329")*w)
    ck.lt("digital", "complement of at most two factors", LOG2, (Q(".6670")-Q(".333"))*w)
    ck.lt("digital", "mode weight sum, using Z<=256 X^.333",
          6*(1+ln(513)+Q(".333")*w), 12*V)

    # The high union uses actual |S|^2; the low set uses the three pieces.
    exponents = [
        ("Remainder", 20, 1064, Q(".000750"), -100),
        ("High rows", 87, 528, ZMIN*Q(".0015"), -547),
        ("Low rows", 67, 356, ZMIN*Q(".0010"), -274),
    ]
    for name, c, k, b, cap in exponents:
        ck.at({"Remainder": "(6.6)", "High rows": "(6.9)", "Low rows": "(6.10)"}[name])
        price = c*TEN+k*logV-b*w
        ck.lt("rows", name+" normalized log", price, cap)
        ck.lt("rows", name+" price decreases", Q(k, w+2), b)
        show(name+" normalized log upper majorant", price, 3)
    ck.at("(6.1)")
    low_s = ck.negligible("rows", "unexceptional amplitude on exceptional minor set",
                          -Q(".03495")*w, 40)
    highrow = ck.negligible("rows", "high-row mass", -547, 40)
    lowrow = ck.negligible("rows", "low-row mass", -274, 40)
    rem = ck.negligible("rows", "pointwise remainder mass", -100, 40)
    rare = 112*(low_s+highrow+3*(900/(V**6)+lowrow+rem))
    ck.lt("rows", "14 times weighted mass divided by N", rare, Q(".000001"))

    period = 40*(30*ln(2*V)+3)/length+14*Q(1, 10**7)
    diag = (t/2+80*logt+ln(3))/(length*LOG2)
    ck.at("(5.3)")
    ck.lt("budget", "period cap", period, period_cap)
    ck.at("(7.1)")
    ck.lt("budget", "diagonal cap", diag, diagonal_cap)
    ck.at("(5.3)")
    ck.lt("budget", "period numerator/t decreases",
          2*t/(2+2*t), ln(2*V))
    show("period cost upper majorant", period, 12)
    show("diagonal ratio upper majorant", diag, 12)
    ck.at("(7.1), (7.4)")
    diag_err = ck.negligible("budget", "diagonal prime-number error", 7*TEN+3*logt-t/2)
    extra = (Q(".000001")+(A+B)*Q(1, 10**7)
             +A*(diag_err+Q(1, 10**7))/length
             +A*SAME*LOG2*max(Q(0), diagonal_cap-Q(".5001")))
    ck.lt("budget", "combined residual including the exceptional set", extra, extras_cap)
    ck.at("(7.5)")
    small_p = ck.negligible("budget", "removal of small primes", LOG2+2*logt-t/4)
    proper = ck.negligible("budget", "removal of proper powers", LOG2+3*logt-ln(LOG2)-t/2)
    ck.lt("budget", "prime removal per tuple", small_p+proper, Q(".00001"))
    ck.lt("budget", "even length conversion", Q(".9999"), (1-1/length)**4)
    if w == 40000000:
        targets = ((Q(".011239"), Q(".0038970"), Q(".0038")),
                   (Q(".017452"), Q(".0060541"), Q(".0060")))
    else:
        targets = ((Q(".011453"), Q(".0039713"), Q(".0039")),
                   (Q(".017666"), Q(".0061284"), Q(".0061")))
    for j, (margin, (signed_min, intermediate, target)) in enumerate(
            zip([Q(".014025"), Q(".020238")], targets)):
        signed = margin-Q(".00240")-period_cap-extras_cap
        ck.at("(7.4)")
        ck.eq("budget", "signed floor", signed, signed_min)
        ck.at("(7.5)")
        result = Q(".9999")/2*(Q(25, 36)*signed-Q(".00001"))
        ck.lt("budget", "weighted count after prime and length conversion", intermediate, result)
        ck.lt("budget", "published floor", target, result)
        show("normalized lower floor, class "+str(2*j), result, 12)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="print every inequality name")
    parser.add_argument("--facet-source", type=Path,
                        help="compare the included table to the original v0.1.0 facet source")
    args = parser.parse_args()
    ck = Checks(args.details)
    constants(ck)
    facet_scalars(ck, Path(__file__).resolve().parent, LOG2, args.facet_source)
    if args.facet_source is None:
        print("facets.tsv: the default checks cover counts, symmetries, largest slope and smallest offset.")
        print("Individual entries are not compared with the pinned source. Use --facet-source for that comparison.")
    order_sum(ck, LOG2)
    verify_series(ck)
    endpoint(ck, 40000000, Q(".000383"), Q(".500101"), Q(".000003"))
    endpoint(ck, 100000000, Q(".00017"), Q(".5001"), Q(".000002"))
    print(f"{sum(ck.counts.values())} checks by group:", ", ".join(f"{k}={v}" for k, v in ck.counts.items()))
    print("PASS")


if __name__ == "__main__":
    main()
