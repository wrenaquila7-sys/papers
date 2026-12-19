# A conditional Goldbach window at \(2^{-14}\)

Under Huang–Li's centred hypothesis at \(N^{1/2-2^{-14}}\), the binary Mangoldt Goldbach count on all sufficiently large even \(N\) has
\[
 \limsup_{2\mid N\to\infty}\left|\frac{G_2(N)}{\mathfrak S(N)N}-1\right|
 <0.995355 .
\]
The switched bound requires an additional product-distribution estimate. The classical cap-four bound at \(2^{-16}\) uses ordinary Bombieri–Vinogradov.

The limiting lower proportion exceeds \(1/220\). Use the same four tents, parity projection, signed-integral comparison and switched odd-composite cap \(3.440568\). The new estimates give an upper \(0.575252\) when both groups of large factors are nonempty, and \(0.00334725\) for the other configurations. The unrounded sum times \(3.440568/2\) gives the result. [Arithmetic cap](TWISTED_WINDOW21_v2.md) · [Fourier conventions and support holes](SPECTRAL_WINDOW21_v2.md) · [Interval checker](checks/separate_groups21.py)

## Two nonempty large groups

Write \(\varepsilon=2^{-13},\ H=35\varepsilon,\ b=2/33,\ \rho=H/b,\ \lambda=27/20\). For a list of small factors write \(s\) for their sum in units of \(b\). The two large groups have masses \(x\) and \(1-bs-x\). Wherever the small difference is nonzero, each group has mass at least \(1/2-H/2-bs\). If both groups are nonempty each mass is also at least \(b\). The larger has mass at least \((1-bs)/2\). Put
\[
 d_1=\max(1,(1/2-H/2)/b-s),\qquad d_2=\max(1,(1/b-s)/2).
\]
Let \(\Omega(d)\) upper-bound \(\sup_{t\ge d}\omega(t)\) and \(J_0(d)\) upper-bound \(\rho_D(d-1)/d\), with \(\rho_D\) the Dickman function. The parity projection bounds the density in units \(b^{-2}\) by the nondecreasing function
\[
 P(s)=(\Omega(d_1)\Omega(d_2)+J_0(d_1)J_0(d_2))/2 .
\]
The supplied bounds on the Buchstab tail are .5672, .565, .562 and .5616 starting at 2, 3, 4 and 6. Below 2 take \(\max(1/d,.5672)\). The code verifies each by the increasing numerator recurrence. For \(j=\lfloor d-1\rfloor\), take \(J_0(d)=c_j/(d\,j!)\) with \(c_0=c_1=1,\ c_2=.62,\ c_j=.3\) thereafter. This uses \(\rho_D(2)<.31,\ \rho_D(3)<.05\), checked from \(1-\log3+\int_1^2\log t\,dt/(1+t)\), and \(j\rho_D(j)\le\rho_D(j-1)\).

Put the full density \(P(s)\) inside the first Cauchy factor. Normalize lengths by \(b\). If the Cauchy weights have Poisson intensity \(w(v)dv/v\) with \(0<w\le\lambda\), couple to the larger intensity \(\lambda\,dv/v\) and let \(X\) be its unit-scale total. Since the support length is bounded by its hull \(\rho+X\), and its unweighted mean is at most \(L_b\) from (1) of the preceding window, a common upper for the first factor's squared geometric part is
\[
 A=P(0)^2 L_b+
 \sum_{j=0}^{164}\big(P((j+1)/10)^2-P(j/10)^2\big)
 \mathbb E[(\rho+X)\mathbf1_{X\ge j/10}].
 \tag{1}
\]
Here \(P(16.5)=1\). The exponential normalization of the first Cauchy factor stays outside \(A\). Every increment is nonnegative.

To certify the moments take \(T=256\), round each jump in \(((j-1)/T,j/T]\), \(2\le j\le T\), up to \(j/T\), and dominate \(X\) by \((S+X')/T\). Here \(X'\) is an independent copy of \(X\) and \(S=\sum jN_j\) has independent Poisson counts of means \(\mu_j=\lambda\log(j/(j-1))\). Its probabilities obey \(p_0=T^{-\lambda}\), \(np_n=\sum_j j\mu_jp_{n-j}\). Integer rounding down at scale \(10^{28}\) gives lower probabilities and thus upper tails. On \(X'\le20\) use \(n=\max(0,\lceil Tt-20\rceil)\) and bound the moment by
\[
 (\rho+20/T)\Pr(S\ge n)+T^{-1}\sum_j j\mu_j\Pr(S\ge n-j).
\]
On \(X'>20\) use the exponential moment at 3 for both its tail and tail first moment, together with independence of \(S\). The mean exponential is \(\exp(\lambda\int_0^1(e^{3v}-1)dv/v)\) and its derivative contributes \(\lambda(e^3-1)/3\). This gives \(A<.030705757\).

## Clipped linear frequency weights

Use \(y=\varepsilon|t|,\ z=v/\varepsilon,\ B=b/\varepsilon\). For the six finite-band pieces choose \(w(z)=\lambda\min(1,z/r)\). Write \(Z(y)=y e^{-\operatorname{Ci}(By)}\). The two Cauchy Euler integrals are
\[
 \lambda(1+\log(B/r)),\qquad
 \lambda^{-1}[2\operatorname{Cin}(By)+K(ry)],\qquad
 K(x)=2\int_0^1(1-\cos(xt))(t^{-2}-t^{-1})\,dt .
\]
Here \(\operatorname{Cin}(z)=\log z+\gamma_E-\operatorname{Ci}(z)\).
Use the reciprocal mixture argument from the preceding window, now with
\[
 Q_r(y)=(e^{1-\gamma_E}/r)^\lambda e^{K(ry)/\lambda}.
\]
The pairs \((r,10000c_r)\) are \((2.25,9260),(.31,546),(.1,129),(.045,33),(.023,19),(.009,13)\).
The regulator \(K\) is increasing, since
\(K'(x)=2(\operatorname{Si}(x)-(1-\cos x)/x)=2\int_0^x(1-\cos t)dt/t^2\).
Its Taylor series has terms \(2(-1)^{j+1}x^{2j}/((2j)!(2j-1)(2j))\). Through \(x=16\) the first 25 terms give an upper bound by the alternating tail. For \(ry>16\) the checker drops that positive denominator term. The other weights and the four-tent cosine primitive are bounded on the same outward \(\pi/8192\) grid as in the preceding proof. The tail beyond \(256\pi\) uses its separated dyadic exponential weights. The maximum of their extra first Euler correction is below \(e^{-100}\) in the exponent. Therefore the nonempty contribution is bounded by
\[
 e^{(\lambda/2+1/\lambda)\gamma_E+e^{-100}}
 (\varepsilon/b)^{3/2-\lambda/2-1/\lambda}
 \frac{\sqrt A}{4\sqrt\pi}(17.321311+.022227).
\]

## One or both groups empty

If exactly one group is empty, the other has positive unsigned density at most \(1/b\). There are two placements. By odd reflection the two small-list differences have the same magnitude, namely \(|D_Vg(0)|\). A nonzero term requires small total at least \(1/2-H/2\). In the case of *no* large factors the small factors have total exactly one. Insert \(1=\sum_i v_i\), mark one point, and integrate out its length. It cancels its reciprocal in the simplex density. All remaining factors are small and have total at least \(1-b\). Its extra Fourier factor \(|1-e^{itv_i}|\) is at most 2. This leaves independent small-factor exponential integrals in both cases.

Put \(J(q)=\int_0^1(e^{qv}-1)dv/v\) and \(C(x)=\int_0^x|1-e^{it}|dt/t\). Fourier inversion and the exponential Markov weight give an upper for the sum of both contributions of
\[
 \frac{\varepsilon}{4\pi}\int_0^\infty |P_4(y)|e^{C(By)}dy
 \left[
 \frac2b e^{2J(2.4)-2.4(1/2-H/2)/b}
 +2e^{2J(3.3)-3.3(1/b-1)}\right].
\]
Here \(P_4\) is the four-tent spectrum, so \(|\widehat g(t)|=\varepsilon^2|P_4(\varepsilon|t|)|/4\). The additional tilted Euler integral is at most \(2J(q)\), by the bound 2 for each Fourier increment. The Fourier series of \(2|\sin(t/2)|\) gives
\[
 C(x)\le\frac4\pi(\log x+\gamma_E)+
 \frac8\pi\sum_{j\ge1}\frac{\log j}{4j^2-1}+\frac8{\pi x}.
\]
For this last error use \(|\operatorname{Ci}(jx)|\le2/(jx)\) and \(\sum(4j^2-1)^{-1}=1/2\). At small \(x\) use monotonicity to evaluate the bound at 8. The log series is enclosed by 400 terms and an integral tail. On each spectral cell Cauchy bounds the integral of the absolute cosine polynomial by the square root of the width times its exact square integral. The \(y^{-3}\) majorant gives the infinite tail. The entire absolute weighted integral is below \(128701\). This proves the empty-group bound and the claimed conditional window.

The sign hypothesis remains open. The switched coefficient also uses distribution of products in moving residue classes.

## The ordinary arithmetic cap

With the classical arithmetic cap four in the same proof, the gap $h=2^{-16}$ gives relative error below $0.967314$, hence a limiting lower proportion above $1/31$. This version dispenses with the improvement from the switched cap $3.440568$. The signed Huang–Li hypothesis is still required. The cutoff is again $1/b=33/2$. The two outward contributions before multiplying by two are $0.479104192$ and $0.004552668$.

Direct interval evaluation with the same cutoff also certifies the nondyadic gaps $h=1/16000$ and $h=1/15900$. The respective switched relative errors are below $0.998947$ and $0.999902$. At the latter gap the limiting lower proportion exceeds $1/10205$. The dyadic $2^{-14}$ gives the larger lower count quoted above.
