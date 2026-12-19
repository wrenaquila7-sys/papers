# A conditional Goldbach window at a deficit of \(2^{-15}\)

Assuming Huang–Li's full centred Möbius-twisted hypothesis through \(N^{1/2-2^{-15}}\), the normalized Mangoldt Goldbach count on all sufficiently large even rows satisfies
\[
 \limsup_{2\mid N\to\infty}|G_2(N)/(\mathfrak S(N)N)-1|
 \le 0.986472.
\]
In particular its limiting lower proportion exceeds \(1/80\). The earlier window reaches \(2^{-18}\). The larger deficit uses the switched odd-composite bound \(C=3.440568\) and the following upper bound on the absolute integral \(\mathcal V\) of the same four-tent odd profile. [Switched arithmetic estimate](TWISTED_WINDOW21_v2.md) · [Outward script](checks/window_ballot21.py)

## Gaps in the cover by subset sums

Use \(\varepsilon=2h\), interval length \(H=35\varepsilon\), small-factor cutoff \(b=1/25\), and small-total cutoff \(\eta=1/2-H/2-2.001b\). In the regular part of (BM1) enlarge the small process to Poisson intensity \(\lambda\,dv/v\) on \((0,b]\). Sort its points \(v_1>v_2>\cdots\) and let \(I\) be the union of \([0,H]\) translated by all their sublist sums (the closure gives the same bounds). Its hull has length \(H+\sum_i v_i\). For each \(i\) the open interval from \(H+\sum_{j>i}v_j\) to \(v_i\), when positive, is a gap at the left. Its reflection in the hull is a gap at the right. The left gaps are disjoint. The right gaps are disjoint. For \(i\ge2\) the left gaps lie below the hull midpoint since \(v_i\le\sum_jv_j/2\). At \(i=1\) the two reflected gaps coincide and are counted only once. Consequently, with \(\rho=H/b\),
\[
 \frac{\mathbb E|I|}{b}\le L_b=\rho+\lambda-
 \frac{e^{-\lambda\gamma_E}}{(\lambda+1)\Gamma(\lambda)}
 \int_\rho^1(2-t^\lambda)(1-\rho/t)^{\lambda+1}\,dt.             \tag{1}
\]
Indeed at a point of size \(v\) the probability there is no larger point is \((v/b)^\lambda\). The total of the smaller points has the law of \(vT\), where \(T\) is the corresponding unit-scale total, independent of the larger points. On \(0<t<1\) the density of \(T\) is \(e^{-\lambda\gamma_E}t^{\lambda-1}/\Gamma(\lambda)\). One way to see the normalization is to take its Laplace transform \(\exp(\lambda\int_0^1(e^{-pv}-1)dv/v)\). Its logarithmic derivative gives \(tf(t)=\lambda\int_0^t f(s)ds\) on that interval, and its asymptotic \(e^{-\lambda\gamma_E}p^{-\lambda}\) as \(p\to\infty\) gives the coefficient. Integrating the gap length by the Poisson insertion formula gives (1). The generalized Dickman distribution here is classical. [Arratia–Barbour–Tavaré](https://www.columbia.edu/cu/simontavare/STpapers-pdf/ABT99a.pdf)

## Overlapping choices of frequency weight

Put \(\lambda=27/20\), \(y=\varepsilon|t|\), \(Z(y)=y\exp(-\operatorname{Ci}(by/\varepsilon))\), continuously extended at zero, and \(Q_i(y)=w_i^\lambda(\sinh(\pi y/w_i)/(\pi y/w_i))^{1/\lambda}\). On a finite frequency interval take positive \(c_i\) of sum one. Split the Fourier transform of the *whole* small difference by multipliers
\[
 m_i(y)=\frac{c_i/Q_i(y)}{\sum_j c_j/Q_j(y)} .
\]
Restrict the original physical integral to \(I\) and then apply the triangle inequality and (BM1) to each piece, retaining the original support for all pieces. With \(W_i=w_i/\varepsilon\) bound the common Euler-integral correction by the one at \(W_{\min}\). Weighted Cauchy gives
\[
 \sum_i\left(\int |P|^2 Z^{2/\lambda} Q_i m_i^2\,dy\right)^{1/2}
 \le \left(\int\frac{|P|^2 Z^{2/\lambda}}{\sum_i c_i/Q_i}\,dy\right)^{1/2}.
\]
This follows by inserting \(\sqrt{c_i}\) into the finite sum. The multipliers are even and bounded, so the frequency decomposition and Plancherel are valid with the original support restriction. Infinite lists enter only after the nonnegative exponential majorants have been obtained.

Use the nine pairs \((w_i,10000c_i)\) given by
\[
 (0.65,9310),(5,440),(7.5,120),(16,35),(24,55),(54,20),
 (81,5),(192,10),(320,5).
\]
At fixed \(y\), \(Z\) is nondecreasing since its logarithmic derivative is \((1-\cos(by/\varepsilon))/y\). Two integrations by parts also give \(|\operatorname{Ci}(u)|\le\min(2/u,1/u+2/u^2)\). The certificate majorizes \(Z\) at \(t=\max(y,.04)\) with this bound. Each \(1/Q_i(y)\) decreases.

For the four tents with \(A=2,3,4,6\) and weights \(3/10,3/10,1/5,1/5\), the profile (BM1) has \(P(y)=D(y)/y^3\), where
\[
 D(y)=\sum_A\frac{8c_A}{A-1/2}
 [\cos(y/2)-\cos((2A-1/2)y)-\tfrac12\cos((A+1/2)y)
                 +\tfrac12\cos((3A-1/2)y)] .
\]
The constant and quadratic Taylor coefficients vanish. Near zero the fourth-order Taylor remainder bounds \(|P|\) by a constant times \(y\). Elsewhere the code integrates the finite cosine polynomial \(D^2\) by its primitive on a \(\pi/8192\) lattice, bounding the nonnegative weights and \(y^{-6}\) at the appropriate endpoints. Beyond \(256\pi\) each dyadic interval \([B,2B]\) uses its own \(w=3B/2\), the absolute coefficient sum for \(D\) after equal frequencies are merged (less than \(7.867013\)), the maximum of the increasing factors at \(2B\), and \(\int_B^\infty y^{-6}dy=B^{-5}/5\). The ratio in the resulting geometric sum is \(2^{-(5/2-\lambda/2-1/\lambda)}\). The aggregate spectral upper is \(17.650415+0.022227\).

The two large-factor-group arguments of Buchstab exceed 2, and the larger exceeds 7. The bounds on \(\omega\) are \(0.5672\) and \(0.5616\) respectively. The script bounds the increasing \(M(u)=u\omega(u)\) by the differential recurrence \(M'(u)=M(u-1)/(u-1)\), using the right numerator and left denominator on every cell. A bound for \(\omega\) on a final unit interval propagates to the right by the same recurrence. The Dickman factors have product at most \(1/(2\cdot7\cdot6!)\). Thus the odd large-group density in units of \(b^{-2}\) is at most \(P_0=(.5672\cdot.5616+1/(2\cdot7\cdot6!))/2\). Multiplying the spectral upper by
\[
 \frac{P_0}{4\sqrt\pi}
 e^{(\lambda/2+1/\lambda)\gamma_E+\lambda e^{-bW_{\min}}/(2bW_{\min})}
 (\varepsilon/b)^{3/2-\lambda/2-1/\lambda}\sqrt{L_b}
\]
gives the regular contribution below \(0.568514\).

## Exceptional small total

In (BM2) use the Markov multiplier \(\exp(q(2-\eta/b))\prod_{v\le b}\exp(qv/b)\), \(q=3/2\), with the original \(\lambda_0=\sqrt2\), \(W_*=.6/\varepsilon\) and \(t_*=1/(32\varepsilon)\). Write \(J(q)=\int_0^1(e^{qx}-1)dx/x\) and \(e_q=e^q-1\). The first new Euler integral is at most \(\lambda_0J(q)\). In the second use \((1-e^{-Wv})^{-1}\le1+1/(Wv)\). For the constant part bound the squared difference by 4, giving \(4J(q)/\lambda_0\). For the remaining term use \(e^{qv/b}-1\le e_q v/b\), and integrate the squared difference as in (BM2), giving \(e_q(.5+4\log(4bW_*))/(\lambda_0 bW_*)\). For the coarse Fourier remainder (MF5) the corresponding additional term is \(3e_q/\lambda_0\). All other factors are unchanged. The interval code sums the positive series for \(J(q)\) with a geometric bound on the tail, uses 600 lower rectangles in the subtracted integral of (1), and gives \(0.0049220\) for the exceptional contribution.

Finally \(\limsup |G_N-1|\le(C/2)\mathcal V\), since the positive and negative continuum integrals agree. Using the unrounded endpoints gives \(0.986471258\) as an upper bound. The cap-four bound from these particular parameters is \(1.146871\). The arithmetic switching input is required at this level.
