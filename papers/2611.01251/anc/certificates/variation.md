# A translated smooth divisor difference on the factorial measure

Let \(dm(V)=\prod_i dv_i/(k!\prod_i v_i)\) on lists \(0<v_i\le1\), summed over \(k\ge0\). Write \(D_V=\prod_{v\in V}(1-E_v)\), where \(E_v\) translates by \(v\). For any fixed smooth compactly supported \(B\), \(f_y(t)=yB((t-c)/y)\), \(0<y\le1\), and \(\delta=1-(1+\log\log 2)/\log 2\),
\[
 \int dm(V)\,\|D_V f_y\|_1
       \ll_B y^\delta(1+\log(1/y))^{-3/2}.                         \tag{1}
\]
Translation by the centre \(c\) preserves this norm. Multiplication of the integrand by \(e^{|V|}\), where \(|V|=\sum v\), costs at most the factor \(\exp(2\int_0^1(e^u-1)\,du/u)\). Expand the weight in extra points and use \(\|D_u F\|_1\le2\|F\|_1\) for each of them.

Here are details of the walk estimate that gives (1). Take a frequency block \(U\le|\xi|\le2U\) at dyadic \(U\ge2\), and \(J=\log_2 U\). Use the support of the whole difference before taking the Fourier triangle inequality. Its support lies in translates of one interval of length \(H\ll_B y\) by negative subset sums. Write \(n_i\) for the counts in \((2^{-i},2^{1-i}]\), \(1\le i\le J\), and \(n_0\) for the smaller parts. Put \(S_j=n_1+\cdots+n_j-j\), let \(m=\min_{0\le j\le J}S_j\), and let \(t\) be the first minimizing index. Fixing the selected subset of the first \(t\) bins gives
\[
 |\operatorname{supp}D_V f_y|^{1/2}
 \ \le\ 2^{m/2}(1+2^J H)^{1/2}
       (1+n_0+2\sum_{d=1}^{J-t}2^{-d}n_{t+d}).
\]
This is the interval-cover bound in Ford's Lemma 3.1, with the scale chosen from the counts. For fixed counts, Cauchy in \(x,V\) and Plancherel cost \(\|\widehat f_y\|_{L^2(\mathrm{block})}\) times the exponential factorial weights \(c_0^{n_0}/n_0!\prod c_i^{n_i}/n_i!\). Here \(c_0=O(1)\) by using weight \(Uv\) in the first Cauchy factor and its reciprocal in the second, and
\[
 c_i^2\le\log 2\,\sup_{U\le|\xi|\le2U}
        \int_{2^{-i}}^{2^{1-i}}|1-e^{i\xi v}|^2\,dv/v,\qquad
 c_i\le c_*+O(2^i/U),\quad c_*=\sqrt2\log2 .
\]
The error follows by integration by parts. The sum of these errors is bounded.

For completeness, the marked count at the first minimum costs an absolute constant. Remove one marked point in bin \(t+d\). For fixed \(d\) and the remaining counts there are at most two possible former minimum locations \(t\). Raising a suffix by one makes its first minimum either the old first minimum or the earliest preceding position at height one higher. The minimum increases by at most one. The insertion factor \(c_{t+d}\) is bounded, and summing \(2^{-d}\) costs one. The \(n_0\) moment also sums absolutely. Increasing the bin rates by positive errors of bounded sum costs \(O(1)\) by superposition, since each insertion increases the minimum by at most one. It remains to sum \(2^{m/2}\) with constant rates \(c_*\).

Put \(q=-\log_2 c_*\), so \(0<q<1/2\). Switching the counts to independent Poisson variables of mean one gives
\[
 e^J2^{-qJ}\mathbb E\,[2^{-(1/2-q)(-m)-q(S_J-m)}].
\]
For \(a,b\ge0\), the probability of \(-m=a,\ S_J-m=b\) is \(O((1+a)(1+b)(1+J)^{-3/2})\). The first and reversed last thirds of the walk satisfy the one-sided bounds \(O((1+a)/\sqrt{1+J})\) and \(O((1+b)/\sqrt{1+J})\). Conditional on their increments the middle third ends at a prescribed value with probability \(O((1+J)^{-1/2})\) by the Poisson mass formula. For either one-sided bound, stop the corresponding centered walk at exit from \((-a-1,\lceil\sqrt J\rceil)\). Poisson excesses above any integer have uniformly bounded first two conditional moments, and the other jump direction is bounded. The first and second moment martingales give upper exit probability \(O((1+a)/\sqrt J)\) and mean exit time \(O((1+a)\sqrt J)\) for \(a<\sqrt J\); the complementary case is automatic. A run of identical increments ensures finite stopping moments at fixed boundaries. These statements also apply to the reversed sign.

After summing the two geometric endpoint weights the block costs
\[
 O\!\left((1+UH)^{1/2}
 U^{3/2-\delta}(1+\log U)^{-3/2}
 \|\widehat f_y\|_{L^2(\mathrm{block})}\right).
\]
The low interval \(|\xi|\le2\) contributes \(O_B(y^2)\) by the small-part argument on the entire unit interval. In the remaining blocks the Fourier norm is \(O_{B,N}(y^2U^{1/2}(1+yU)^{-N})\). Summing below and above \(U=1/y\) proves (1). Initial lower cutoffs can be imposed before these positive bounds and taken to zero afterwards.

This continuum first-moment argument uses the multiplication-table support estimate of Kevin Ford and the signed divisor-sum framework of Granville, Koukoulopoulos and Maynard. [Ford, §3](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf) · [Granville–Koukoulopoulos–Maynard](https://doi.org/10.24033/asens.2478)
