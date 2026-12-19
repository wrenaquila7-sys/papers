# Conditioning the spatial estimate on the largest small factor

Let the variables, spatial shift and first-factor geometry be as in [the spatial estimate](SPATIAL_WINDOW23.md). Here all small point sizes are in units of the largest allowed size. Write \(m\) for their maximum, with zero for an empty list. Choose \(0<a_1<\cdots<a_k<1\) above each clipping point \(r/B\). For a nondecreasing positive step weight \(t(m)\) let \(t_i\) be its value on \((a_{i-1},a_i]\), with \(a_0=0,a_{k+1}=1\). Divide the squared geometric Cauchy factor by \(t(m)\) and multiply the squared spectral factor by \(t(m)\). This weight is common to all frequency terms for each list.

Let \(A(a)\) be an upper bound for the geometric square times the indicator \(m\le a\), with its Euler normalization already removed. Clipping is inactive above \(a\) and the probability of no points there is \(a^\lambda\). Given this event the process below \(a\) is dominated by a rescaled copy of the standard Poisson process. A valid bound is
\[
 A(a)= a^\lambda\left\{\mathbb E[P(aX)^2 H_q(\rho+aX)]-
 P(0)^2 a G_{qa}(\rho/a)\right\}.
\]
The gap term vanishes when \(\rho\ge a\). Domination of the centred hull and the lower bound from the two outer holes apply after rescaling. One can also subtract the further gaps below. Upper-bound the full first factor by
\[
 A(1)/t_{k+1}+\sum_{i=1}^k(1/t_i-1/t_{i+1})A(a_i).
\]
All coefficients are nonnegative.

On the squared shifted Fourier line, the jump intensity above \(a\) is \((2/\lambda)(\cosh(qv)-\cos(Byv))\,dv/v\). Its void probability \(p_a(y)\) multiplies the unrestricted spectral measure on the event \(m\le a\). The weighted energy equals the unweighted energy times
\[
   t_{k+1}-\sum_{i=1}^k(t_{i+1}-t_i)p_{a_i}(y).
\]
This factor is independent of the small-scale clip. For a frequency cell with left endpoint \(y_0>0\),
\[
 p_a(y)\ge\exp\!\left[-\tfrac2\lambda\left(\int_a^1\cosh(qv)\frac{dv}v+
   \min\!\left\{\log(1/a),\frac{2(1+1/a)}{By_0}\right\}\right)\right].
\]
This uses integration by parts for the cosine integral; at zero use the logarithmic bound alone. The finite-band reciprocal mixture and dyadic norm tail keep the same multipliers. Each term can use a uniform upper on the new factor at and beyond its left spectral endpoint.

## Additional disjoint gaps

At a point \(v>\rho\) let \(T\) and \(Y\) be the totals below and above it. A prefix subset of the larger points with sum \(z\) has a full gap of length \((v-\rho-T)_+\) centred at \(z-Y/2\) whenever every other prefix subset sum differs from \(z\) by at least \(v\). This follows by placing the containing interval from every prefix relative to the candidate gap. Both endpoints belong to the subset-interval cover. At distinct \(v\) the right endpoints before centering are finite subsums with different least terms and are distinct almost surely. Thus all the counted gaps are disjoint. All previous points and the centres stay fixed under thinning below the clipping scale. Reducing \(T\) only enlarges a certified gap.

In particular let \(w\) be the smallest point above \(v\). If the next such point is at least \(w+v\), there are two more gaps at offsets \(w,Y-w\) in addition to the two outer ones. Condition on \(w\); the other larger points have total \(Z\) from a process on \((w+v,1)\) conditional on being nonempty. The void and insertion density for this event is
\[
    \lambda (v/(w+v))^\lambda [1-(w+v)^\lambda],dw/w,\qquad v<w<1-v .
\]
The expected squared offset of twice a point in the two gaps, length-biased as in the spatial note, is \(D_2/3+\mathbb E[(Z-w)^2\mid Z>0]\). The expected gap length conditional on \(v\) is unchanged. This gives a nonnegative double integral for the extra removed weighted length. The same isolation condition applies to other subsets; this formula uses the smallest preceding point and its reflection only.

The six step weights \((.60,.77,.91,1,1,1)\), clipped at maxima \(.12,.25,.45,.65,.82,1\), certify \(h=1/11500\). The two contributions are below .576221514 and .003044401, giving relative error below **.996501886** with the switched coefficient, and limiting proportion above **1/286**. An earlier floating calculation of maximum classes already proposed using maximum-conditioned Cauchy; the outward shifted-line calculation and the interior-gap selection here are subsequent. [Interval calculation](checks/maximum23_verify.py) · [Output](checks/maximum11500_23.out)

The classical coefficient four at \(h=2^{-15}\) gives relative error below .998300112 and limiting lower proportion above \(1/589\). The two contributions before multiplying by two are .495366868 and .003783188, rounded upwards. At \(h=1/40000\) the error is below .973826 and the lower proportion exceeds \(1/39\). Both use the radius-15 spline, \(1/b=33/2\), \(q=3/5\), and the nondecreasing six-step weights in their outputs. The open signed hypothesis is required in both. [Dyadic enclosure](checks/classical32768_23.out) · [Non-dyadic enclosure](checks/classical40000_23.out) · [Spline](checks/spline23_15900.json)
