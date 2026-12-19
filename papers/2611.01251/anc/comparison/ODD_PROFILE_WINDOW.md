# The odd divisor profile and the conditional Goldbach estimate below the square root

Let \(N\) tend to infinity through even integers, \(L=\log N\), \(S=\mathfrak S(N)\), and \(G_N=(SN)^{-1}\sum_{0<n<N}\Lambda(n)\Lambda(N-n)\). Assume Huang and Li's centred Möbius-twisted distribution estimate at \(N^{1/2-h}\), with fixed \(h>0\). Write \(C\) for an upper coefficient on the limiting prime-partner mass of rough odd composite factor boxes, relative to the simplex measure below. The classical linear sieve gives \(C=4\). We prove
\[
                         \limsup |G_N-1|\le (C/2)\mathcal V(g).
\]
The signed arithmetic hypothesis remains open. The use of a separate switched coefficient is described in the [arithmetic comparison](TWISTED_WINDOW21_v2.md). [Huang and Li, Theorem 1 and Corollary 1](https://arxiv.org/pdf/2005.03811)

## The profile and complementary divisors

Set \(a=1/2,\ c=a-h,\ \varepsilon=2h\). For \(A=2,3,4,6\) put \(\psi_A(t)=(A-|t|)_+\). Convolve \(\psi_A(t+A)-\psi_A(t-A)\) with the uniform probability density on \([-A+1/2,A-1/2]\) to obtain \(B_A\). Let \(B=\sum_A c_A B_A\), with coefficients \(3/10,3/10,1/5,1/5\) in that order, and set \(g(t)=\varepsilon B((t-a)/\varepsilon)\). Each convolved difference is odd and equals \(-t\) for \(|t|\le1/2\), by averaging its linear central segment. Its support is contained in \([-3A+1/2,3A-1/2]\). Thus the support of \(g\) has length \(H=35\varepsilon\), and \(g(t)=a-t\) on \([a-h,a+h]\). We take \(h\) sufficiently small that the support is interior. The function is continuously differentiable and piecewise quadratic.

Write \(Dg(n)=\sum_{d\mid n}\mu(d)g(\log d/L)\), and for a list of exponents \(U\) use \(D_Ug(x)=\prod_{u\in U}(1-E_u)g(x)\), with \(E_ug(x)=g(x+u)\). Set \(f(t)=(a-t-g(t))\mathbf1_{t<a}\) on \([0,1]\). It is supported through \(c\), and
\[
                     a-t=f(t)-f(1-t)+g(t).
\]
For \(n>1\), the full difference of the left side equals \(\Lambda(n)/L\). For a squarefree partner of total \(v=\log n/L\), complementation of each divisor gives \(D_U(f(v-\cdot))(0)=\mu(n)D_U f(0)\). The moving total can be replaced by one in the normalized first mean. First fix a lower factor exponent \(\delta>0\), so that there are at most \(1/\delta\) factors, and take \(n\ge N/L^{40}\). Lipschitz continuity gives an error \(O_h(2^{1/\delta}\log L/L)\) per list. The mass of these rough lists is bounded after normalization by the factor-box estimate below. The discarded end costs \(o(1)\) by Cauchy–Schwarz and the divisor second moment. The same argument discards a repeated prime above \(N^\delta\), using \(\sum_{q>N^\delta}N/q^2\ll N^{1-\delta}\). The small-prime estimate below then allows \(\delta\downarrow0\).

For \(H_z(t)=(z-t)_+\), the ordinary first mean of \(D H_z\), with multiplier \(L\log p/(SN)\) at \(n=N-p\), tends to one for \(z\) in a compact subinterval of \((0,1/2)\). On expansion, Bombieri–Vinogradov controls the remainders, and the principal term uses
\[
  \sum_{d\le N^z,(d,N)=1}\frac{\mu(d)\log(N^z/d)}{\varphi(d)}=S(1+o(1)).
\]
The Euler product is \(\zeta(1+s)^{-1}\) times a factor with value \(S\) at zero, giving the displayed smoothed Möbius mean. The centred signed estimate gives zero first mean after multiplication by \(\mu(N-p)\) for \(z\le c\) in this range. Indeed choose a prime \(r\nmid N\) below \(2L\). The class \(p\equiv N\pmod{r^2}\) has zero twisted sum, forcing the full twisted centre to be \(o(N)\) by the hypothesis at this single square modulus. Proper powers in the prime slot are negligible in the diagonal sums by the divisor bound. Since \(f=\int H_z\,df'(z)\) on \([0,1]\), its ordinary first mean is \(-f'(0)=1\) and its signed first mean is zero. Terms with \(p\mid N\) or \(n=1\) are negligible. Thus
\[
 G_N-1=\frac L{SN}\sum_{p<N}\log p\,Dg(N-p)+o(1). \tag{BM0}
\]

We use the following small-prime localization for each profile \(\phi\in\{g,f,f(1-\cdot)\}\):
\[
 \lim_{\delta\downarrow0}\limsup_{2\mid N\to\infty}
   \frac{L^2}{SN}\sum_{p<N,\,n=N-p>1,\,P^-(n)\le N^\delta}|D \phi(n)|=0. \tag{S6}
\]
We prove (S6) directly from the smoothness of the four tents. Extend these profiles off \([0,1]\) as compactly supported \(C^1\) functions with second derivative of bounded variation. Their Fourier transforms decay as \(O_h((1+|t|)^{-3})\).

The shifted-prime upper bound from the corrected polynomial-value sieve gives, for nonnegative multiplicative \(F\) bounded by a fixed constant on prime powers,
\[
   \frac{L^2}{SN}\sum_{p<N}F(N-p)\ll \exp\!\left(\sum_{q\le N}\frac{F(q)}q\right).
\]
Here \(q\) denotes a prime. This is the two-linear-polynomial case with a prime in the first slot. The common-root correction at primes dividing \(N\) is absorbed by \(S\). [Henriot, corrected Theorem 5](https://doi.org/10.1017/S0305004114000280)

Apply it to the absolute exponential difference with \(F(q^j)=|1-e^{it\log q/L}|\). Its prime sum is at most \((4/\pi)\log(2+|t|)+O(1+\log\log(3+|t|))\). Indeed primes with \(\log q\le K\log^2(3+|t|)\) cost \(O(1+\log\log(3+|t|))\) by Mertens. Above this cutoff partial summation and the classical prime number theorem with error \(O(xe^{-c\sqrt{\log x}})\) replace the sum by its logarithmic integral with bounded error for large fixed \(K\). The derivative of the local weight with respect to \(\log q\) is bounded almost everywhere by \(|t|/L\). The full integral is \(\int_0^{|t|}|1-e^{iv}|\,dv/v\), which has the asserted leading coefficient by periodicity. This yields an integrable Fourier majorant. At fixed \(t\) and small \(\delta\), the presence of a prime \(q\le N^\delta\) saves a factor \((|t|\delta)^{1/2}\) on replacing the local weights there by their square roots. The replacement has bounded prime sum for fixed \(t\) since \(\sum_{q\le N}(\log q/L)^{1/2}/q\ll1\). Dominated convergence gives the required small-prime removal directly for all three profiles, including at nonsquarefree partners since the Möbius difference uses only distinct primes.

## Variation at fixed total

At total one put \(d\nu_k=du_1\cdots du_{k-1}/(k!\prod_i u_i)\) on \(u_i>0,\ \sum u_i=1\), with unit prime mass. For the interior profile the ordinary upper bound is
\[
 \mathcal V(g)=\sum_{k\ge1}\int |D_U g(0)|\,d\nu_k,\qquad
 \limsup\frac{L^2}{SN}\sum_{p<N}|Dg(N-p)|\le4\mathcal V(g). \tag{MF2}
\]
On a fixed rough simplex divide the factor sizes into finitely many cells. Products of distinct primes in those cells satisfy ordinary distribution to each strict half level. Sieve the complementary prime slot from above at level \(N^\tau\), sifting to \(N^{\tau/2}\). Its upper coefficient is \(2/\tau+o(1)\) after the local densities are included. The extra local factor at primes dividing the rough product is \(1+o_\delta(1)\) as \(N\to\infty\). The ordinary PNT for tuples on the cells gives the simplex measure including the factorial for repeated intervals. Let the mesh go to zero, \(\tau\uparrow1/2\), then \(\delta\downarrow0\). This reasoning applies to each nonnegative continuous weight on the rough boxes, hence to the positive and negative parts separately. [Liu, Park and Song, Theorem 3.2](https://doi.org/10.1007/s40993-017-0089-3)

Oddness of \(g\) about \(1/2\) pairs complementary sublists to give zero at every even arity. Its prime term also vanishes. The baseline mean over all arities is zero. For the exponential \(e^{izt}\), integrate the full difference at total \(v>0\) and take the Laplace transform in \(v\). The factorial series gives
\[
 \exp\!\left(\int_0^\infty (1-e^{izu})e^{-su}\,du/u\right)-1=-iz/s.
\]
The density is continuous at positive totals by simplex scaling, so its value at one is \(-iz\). Absolute Fourier inversion for \(g\) follows by marking a part with its own size, summing these sizes to one, and allowing the unmarked parts to vary freely. This bounds the absolute sum by \(2\exp(\int_0^1 |1-e^{izu}|du/u)\ll(2+|z|)^{4/\pi}\). Thus \(\sum_k\int D_Ug(0)\,d\nu_k=-g'(0)=0\). Its positive and negative parts each have integral \(\mathcal V(g)/2\). Applying the upper coefficient \(C\) to each part in (BM0) proves the claimed bound. Here \(\log p\le L\). The argument of this and the preceding section uses only that \(g\) is odd about \(1/2\), compactly supported in \((0,1)\), continuously differentiable with second derivative of bounded variation, and equal to \(a-t\) on \([a-h,a+h]\). It therefore applies unchanged to the odd quadratic splines with unit negative core slope in the spatial and maximum-conditioned estimates.


## An exact two-mark identity and a Fourier bound

Assume \(g\) vanishes near 0 and 1. Set \(b(s)=g(s)/(s(1-s))\) on \((0,1)\) and zero elsewhere. On a partition of one multiply each subset contribution by
\(s(1-s)=\sum_{i\in I,\,j\notin I}u_i u_j\), where \(s=\sum_{i\in I}u_i\). Then exactly
\[
 D_{\bf u}g(0)=-\sum_{i\ne j}u_i u_j\,D_{{\bf u}\setminus\{i,j\}}b(u_i).       \tag{MF3}
\]
The empty and full subsets give zero. Marking cancels both factors in the simplex denominator. On writing \(x=u_i,\ u_j=1-x-\sum v_i\) the remaining \(l=k-2\) parts range freely subject to their total. The triangle inequality gives
\[
 \mathcal V(g)\le \sum_{l\ge0}{1\over l!}\int_{\sum v_i<1}\!
     \left(\prod_i{dv_i\over v_i}\right)
          \int_0^{1-\sum v_i}|D_{\bf v}b(x)|\,dx.                    \tag{MF4}
\]
For a dyadic \(U=1,2,4,\ldots\) take the frequency block \(U<|t|\le2U\), enlarged to \(|t|\le2\) for \(U=1\). Use \(\widehat b(t)=\int b(x)e^{-itx}dx\), \(\lambda=\sqrt2\), and \(w(v)=\lambda\min(1,Uv)\). Bound the inner interval norm in (MF4) by the full-line \(L^2\) norm, sum the Fourier blocks by the triangle inequality, then enlarge the remaining domain to \(0<v_i<1\). Cauchy–Schwarz with \(\prod_i w(v_i)\) under the exponential series measure gives a bound for the contribution of the block:
\[
 (2\pi)^{-1/2}\exp\!\left({1\over2}\int_0^1w(v){dv\over v}
 +{1\over2}\sup_{t\ {\rm in\ block}}\int_0^1 {|1-e^{itv}|^2\over w(v)}{dv\over v}\right)
                  \|\widehat b\|_{L^2({\rm block})}.
\]
Indeed the integrals of products over all \(l\) give exponentials on each side of Cauchy. The first exponent integral is \(\lambda(1+\log U)\). In the second, \(v\le 1/U\) costs \(4/\lambda\) by \(|1-e^{itv}|\le2Uv\). On the rest the cosine term in \(2-2\cos(tv)\) has integral against \(dv/v\) of absolute value at most 4, since \(|\int_a^b\cos z\,dz/z|\le2/a\) for \(b\ge a\ge1\). This part is empty on the enlarged first block. Thus the second integral is at most \((2\log U+8)/\lambda\). We obtain the explicit norm bound
\[
          \mathcal V(g)\le {e^{(\lambda+8/\lambda)/2}\over\sqrt{2\pi}}
                   \sum_U U^{\sqrt2}\|\widehat b\|_{L^2({\rm block})}.        \tag{MF5}
\]
Nonnegative truncation and then convergence of the right side justify all infinite sums. The two logarithmic marks correspond to choosing one factor in a divisor and one in its complement. [Granville, Koukoulopoulos and Maynard](https://doi.org/10.24033/asens.2478)

## The exponential weight for the marked factors

Put \(b(x)=g(x)/(x(1-x))\) on (0,1), extended by zero. The exact two-mark identity (MF3) bounds \(\mathcal V(g)\) by (MF4). For a Fourier block of b use Plancherel in its remaining real variable, with the Fourier convention \(\widehat b(t)=\int b(x)e^{-itx}dx\). Let \(\lambda=\sqrt2, a=1+\lambda, d=\lambda\), \(C_a=e^{a-1}/a\). At any bandwidth parameter W>0 put \(w(v)=\lambda(1-e^{-Wv})\). In the first factor of the marked Cauchy inequality retain the leftover x-length \(1-\sum v_i\); it is at most \(C_a e^{-a\sum v_i}\). In its second factor the constraint \(\sum v_i<1\) costs at most \(e^d e^{-d\sum v_i}\). The exponential series over all unmarked parts factorizes. For this block its contribution is bounded by
\[
 {\sqrt{C_a e^d}\over\sqrt{2\pi}}(1+W/a)^{\lambda/2}
 \left[\int_{\rm block}|\widehat b(t)|^2
       \left\{(1+t^2/d^2){\sinh(\pi |t|/W)\over\pi |t|/W}\right\}^{1/\lambda}dt\right]^{1/2}.             \tag{EM3}
\]
In detail, the first Euler integral is \(\lambda\log(1+W/a)\). For the second expand \((1-e^{-Wv})^{-1}\) geometrically, giving \(\lambda^{-1}\sum_{j\ge0}\log(1+t^2/(d+jW)^2)\). Bound \(d+jW\ge jW\) for j≥1 and use Euler's product for the hyperbolic sine. Apply the triangle inequality to the frequency blocks before summing.

## The Buchstab and Dickman measures

For the four-tent estimates below take \(b=1/32,\ \eta=.43,\ \lambda=\sqrt2,\ \sigma=3/2-\sqrt2\). Here \(b\) is a factor cutoff, and the marked profile above is \(g(x)/(x(1-x))\). The inequalities on the support used below hold, in particular, for \(h\le 2^{-18}\).

Call factors of size at most b small, write their list as V and its total as s. First restrict to \(s\le\eta\). Expand the differences for the large factors and take absolute values, keeping all the small differences together. In each resulting term the two groups of large factors have totals x and \(1-s-x\). Their unsigned and signed convolution exponentials up to total one are
\[
 U_b=\delta_0+b^{-1}\omega(x/b)\,dx,\qquad
 V_b=\delta_0-x^{-1}\rho(x/b-1)1_{x\ge b}\,dx.
\]
Here ω is Buchstab's function (zero below one), ρ is Dickman's function (one on [0,1]). Indeed multiplication of each nonempty convolution density by x marks one part, giving the renewal equations. For the signed law the cumulative signed mass up to x satisfies \(xF'(x)=-F(x-b)\) for \(x>b\), with F=1 below b. For the unsigned law \(u\omega(u)=1+\int_1^{u-1}\omega(t)dt\) for u≥1 with empty integral zero. In particular \(\omega(u)\le.57\) for u≥2: on [2,3] maximize \((1+\log(u-1))/u\), and for u≥3 propagate the bound by the delay equation for \(u\omega(u)\). (The maximum of ω on [2,∞) is known to be 0.5671432904… at u = 2.7632…; Cheer–Goldston, Math. Comp. 55 (1990); Fan–Pomerance, J. Number Theory 254 (2024).) The identity \(u\rho(u)=\int_{u-1}^u\rho(t)dt\) gives \(0\le\rho(u)\le1/\lfloor u\rfloor!\), which also follows from the classical \(\rho(u)\le1/\Gamma(u+1)\). These renewal functions and Poisson interpretations are classical. [Arratia–Barbour–Tavaré](https://www.columbia.edu/cu/simontavare/STpapers-pdf/ABT99a.pdf)

Only translates where \(D_Vg(x)\) can be nonzero are needed. Both totals are at least \(1/2-H/2-s>2b\) in this range. Their maximum is at least \((1-\eta)/2>9b\). The density of the two large sums with total list parity odd, conditional on V, is half the unsigned density product minus \((-1)^{|V|}/2\) times the signed density product (the two measures are convoluted at fixed combined total). It is consequently at most \(P_0/b^2\), where
\[
                     P_0=(.57^2+1/(2\cdot9\cdot8!))/2.
\]
The empty atoms do not contribute on this support. Every ordering and choice of the two groups has its exponential-series factorial. This step retains the cancellation of the entire even sector.

## Cauchy estimate and its numerical constants

For a spectral interval with parameter W let \(w(v)=\lambda(1-e^{-Wv})\). On the regular part the remaining integral is bounded by \(P_0/b^2\) times the exponential integral over small lists V of \(\int_{I(V)}|D_Vg(x)|dx\), where \(I(V)\) is the union of all translates of its support by negative sublist totals. Perform Cauchy as for (EM3) after restricting to this support and splitting into frequency intervals. The square of the first factor is
\[
 \exp\!\left(\int_0^b w(v)dv/v\right)\,\mathbb E_w|I(V)|.
\]
Here V has Poisson intensity \(w(v)dv/v\). Its mean union length is at most b times the number \(L_J\) estimated below by adding points to make intensity \(\lambda dv/v\). The full union only grows on adding points, and the sum of the infinitely many small added sizes is finite almost surely. The second factor squared is the integral of \(|\widehat g(t)|^2\exp(J(t))dt/(2\pi)\) on the frequency interval, with
\[
 J(t)=\int_0^b\frac{2-2\cos(tv)}{\lambda(1-e^{-Wv})}\frac{dv}{v}.
\]
The first exponential integral is \(\lambda(\log(bW)+\gamma+E_1(bW))\), \(E_1(x)\le e^{-x}/x\). Split \((1-e^{-Wv})^{-1}\) as its geometric series. For the term of index zero, \(\int_0^T(1-\cos x)dx/x=\log T+\gamma-\mathrm{Ci}(T)\) and \(|\mathrm{Ci}(T)|\le2/T\). For \(|t|<t_*=1/(32\varepsilon)\) use the monotonicity of this integral. The positive-index terms are bounded by extending to infinity and using Euler's product as in (EM3). Together,
\[
 J(t)\le \lambda^{-1}\left(2\log(b\max(|t|,t_*))+2\gamma+
     4/(bt_*)+\log\frac{\sinh(\pi|t|/W)}{\pi|t|/W}\right).
\]

Write \(a=1+\lambda,\ d=\lambda\) and \(K_0=e^{(a-1+d)/2}/(\sqrt{a\pi}\,a^{\lambda/2}d^{1/\lambda})\). In the variable \(y=\varepsilon|t|\) put
\[
 P(y)=\sum_A 8c_AA^2\sin(Ay)\operatorname{sinc}^2(Ay/2)
                         \operatorname{sinc}((A-1/2)y).
\]
Its absolute value times \(\varepsilon^2\) is the Fourier amplitude of \(4g\). On a spectral interval B with \(w_0=W\varepsilon\) define
\[
 T(B)=K_0w_0^{\lambda/2}
 \left[\int_B P(y)^2\max(y,1/32)^{2/\lambda}
       \left(\frac{\sinh(\pi y/w_0)}{\pi y/w_0}\right)^{1/\lambda}dy\right]^{1/2}.
\]
Use \([0,19/8],[19/8,22],[22,128]\) with \(w_0=3/5,27/4,42\), then each dyadic \([B,2B]\) for B≥128 with \(w_0=3B/2\). The sum of T is less than 11.27. The three finite integrals use direct interval enclosures of the four sines and sinc factors on 2200, 5200 and 8200 cells, respectively. [Interval certificate](checks/odd_profile_certificate.py) · [output](checks/odd_profile_certificate.out) For the tail bound \(|P(y)|\le(\sum_A32c_A/(A-1/2))y^{-3}\), integrate \(y^{-6}\) and use the geometric remainder. With \(W_*=(3/5)/\varepsilon\) the regular bound divided by \(\varepsilon^\sigma\sum T\) is at most
\[
 R=\frac{P_0 e^{\lambda\gamma}b^{\lambda-3/2}\sqrt{L_J}}{4\sqrt\pi K_0}
       \exp\!\left(\frac{\lambda e^{-bW_*}}{2bW_*}+\frac{2}{\lambda bt_*}\right).
                                                                         \tag{BM1}
\]
The four in the denominator is from the transform of 4g.

## The exceptional small-factor total

For \(s>\eta\) use the two marked factors in (MF3). Removing them loses at most 2b of **small** total. Insert the factor \(e^{2-\eta/b}\prod_v e^{(v/b)1_{v\le b}}\) in (MF4) on the remaining parts, then extend to every list. In the proof of (EM3), the new first Euler integral increases by at most \(\lambda(e-1)\), using \(e^{v/b}-1\le(e-1)v/b\). The second increases by at most
\[
       (e-1)\lambda^{-1}(4+c),\qquad
       c=(1/2+4\log(4bW_*))/(bW_*).
\]
In fact \((1-e^{-Wv})^{-1}\le1+1/(Wv)\). All the chosen intervals have \(|t|\le4W\), and the integral of \(|1-e^{itv}|^2dv/v\) up to b is at most \(1/2+4\log(4bW)\) by cutting at \(1/(4W)\). After division by bW this bound decreases in the present range. Thus the exceptional bound for 4g, divided by \(\varepsilon^\sigma\sum T\), is
\[
 R'=e^{2-\eta/b+(\lambda+(4+c)/\lambda)(e-1)/2}
          (1+a/W_*)^{\lambda/2}(1+d^2/t_*^2)^{1/(2\lambda)}.            \tag{BM2}
\]

The actual marked profile is \(4g+e_0=g(x)/(x(1-x))\). On its support the reciprocal minus four and its first three derivatives are bounded by \(6000\varepsilon^2,610\varepsilon,40,100\). The first four L¹ derivative norms of g (the third derivative in total variation) are bounded by \(72\varepsilon^2,24\varepsilon,8,6/\varepsilon\) directly from the tents and boxes. Thus \(|\widehat e_0(t)|\le450000\min(\varepsilon^4,\varepsilon |t|^{-3})\). The dyadic (MF5) bound for this error is at most \(10^8\varepsilon^{2+\sigma}\), by summing the two geometric ranges. This term is needed only on the exceptional set. In the proof of (MF5) both Cauchy Euler integrals have the same extra factors as just estimated, now with \(w(v)=\lambda\min(1,Uv)\), \(|t|\le2U\). Putting x=bU gives \(x^{-1}\int_0^b |1-e^{itv}|^2dv/v\le3\): use \(2x\) for \(x\le1\) and \((2+4\log x)/x\) for \(x\ge1\). Hence the exceptional multiplier for this term is at most \(R''=e^{2-\eta/b+(\lambda+7/\lambda)(e-1)/2}\).

## An outward bound for the translated support

For a chosen integer J divide \((b2^{-J},b]\) into dyadic bins i=1,…,J in decreasing size. Under the enlarged intensity their counts \(n_i\) are independent Poisson of mean \(\mu=\lambda\log2\). Choose the earliest minimum t of \(\sum_{i\le j}n_i-j\) over \(0\le j\le J\). The length is at most \(2^{\sum_{i\le t}n_i}(H+\sum_{v\le b2^{-t}}v)\). Let \(A_t\) be the prefix expectation of \(2^{\sum n_i}\) on an earliest strict terminal minimum, with \(A_0=1\). Reversing the prefix gives the constraints of strictly fewer than d arrivals at all d steps. Let \(B_k\) be the probability of at least d arrivals at every step \(d\le k\), and \(C_k=\sum_{i=1}^k 2^{-i}\) times the corresponding survival probabilities with one extra arrival in bin i, with this sum understood termwise. The prefix and suffix are independent. By inserting one point in each possible suffix bin, whose total first moment is \(\lambda b2^{-i}\) in bin i, this proves
\[
 \mathbb E_w|I(V)|/b\le L_J=
 \sum_{t=0}^J A_t\left[(H/b+\lambda 2^{-J})B_{J-t}
                               +\lambda 2^{-t}C_{J-t}\right].            \tag{BM3}
\]
The unbinned tail has independent mean \(\lambda b2^{-J}\). All quantities are bounded by finite interval arithmetic. For the suffix, the number at a first violation at step d is exactly d−1. Summing these probabilities computes \(1-B_k\); carrying the weighted bin count computes \(C_k=\mu^{-1}\mathbb E[1_{\rm survival}\sum_{i\le k}2^{-i}n_i]\). Counts at or above the last required step cannot first violate later. [Support calculation and combined certificate](checks/odd_profile_certificate.py) · [output](checks/odd_profile_certificate.out)

The classical relative error is at most \(2\varepsilon^\sigma[11.27(R+R')+10^8\varepsilon^2 R'']\). The factor 2 is the classical coefficient four divided by two. The same positive and negative mass argument applies when the ordinary upper coefficient on the contributing boxes is replaced by a valid switched estimate. The subsequent two-group, spatial and maximum-conditioned estimates give the numerical bounds quoted in the main paper. [Two-group estimate](SEPARATE_GROUPS21_v2.md) · [Spatial estimate](SPATIAL_WINDOW23.md) · [Maximum-conditioned estimate](MAXIMUM_WINDOW23.md)
