# Removing narrow divisor ranges after the stopped construction

Let a positive measure on histories leave \(k\) open paths of total length one, all at least \(\eta>0\). Given a history their residual permutation is uniform. Assume its unsigned physical image is dominated by \(d\nu_1\), the usual factorial simplex measure including its prime atom. For a Borel set \(E\subset(0,1)\) the single-circle mass of histories with a proper nonempty path subset of length in \(E\) is at most
\[
  2^{\lfloor1/\eta\rfloor}\eta^{-2}|E|.                             \tag{1}
\]
Here the single-circle mass before masking assigns each history its weight times \(1/k\), the full-cycle probability. No density for the open path lengths is assumed.

Choose one offending subset \(S\) canonically at each bad history. If \(j=\#S\), the conditional probability that \(S\) forms one residual cycle is \(1/(j\binom{k}{j})\ge1/(k2^k)\). Such an image has a marked cycle with length \(t\in E\) and at least one other cycle. Integrate and compare the full-cycle mass to this unsigned image, paying at most \(2^{\lfloor1/\eta\rfloor}\). The marked factorial mass on the right is at most \(\int_{E\cap[\eta,1-\eta]}W_\eta(1-t)\,dt/t\), where \(W_\eta(y)\le1/\eta\) by Buchstab's recurrence. This proves (1). The conditioning uses the same path histories at the masked and unmasked stages, so the argument also applies after predictable contractions and finite truncations.

Write \(h=1/2-\alpha,\ L=\log(2/h)\). For the stopped construction one may prescribe any compact forbidden divisor set \(E\subset[0,1/2]\) of Lebesgue measure at most \(\exp(-K/h^2)\), with \(K\) a sufficiently large absolute constant. Complete prime removal, the hard factor floor \(c h^2\), and the cap \(O(L/(h\log L))\) still hold in both arithmetic models. Choose a slightly larger open set of at most twice the allowed measure. Kill histories with a proper path subset in a neighbourhood of \(E\) using a smooth symmetric mask, supported in the larger exclusion. The cost on the prime before correction is \(O(2^{1/\eta}\eta^{-2}|E|)\), which is \(o(h^2\exp(-A_0L/h))\) for \(\eta=c h^2\) after \(K\) has been fixed. The stopped cap and the small-cycle reserve survive the mask. In the fixed-point correction the \(M=O(1/h)\) almost-equal atoms have a proper subset sum density \(O(M^3)\) under the conditioned displacement law, as shown in the lifting companion's subsection on additional bilinear ranges. A union bound costs \(O(2^M M^3 |E|)=o(1)\) of its prime value. Normalize it back to one, at most doubling its norm. Its support, rows and the final positivity reserve are as in the paper. The earlier quadratic-cap model in the companion already allowed total length \(\exp(-K/h^2)\). The additional conclusion at this scale is the smaller cap from the stopped construction.

If a prime fraction \(e^{-T}\) may survive, \(T\ge1\), one may take a factor floor \(\eta\gg\max(h^2,h\log(L+T)/(L+T))\) and exclude a set of measure
\[
       \exp\bigl(-K[T+1/\eta]\bigr).                                 \tag{2}
\]
Use the partial construction with \(T+\log 4\), then (1) leaves enough prime reserve for the mask and smoothing. When the \(h^2\) floor is obtained from the corrected full model, use the preceding complete-removal statement instead; its permitted measure covers (2) on decreasing the absolute floor constant and increasing \(K\).

For example the ordinary exponent can exceed one half by \(\exp(-K/h^2)\) with complete prime removal and the stopped cap, at signed level \(1/2-h\). Take \(E\) to be a closed interval of twice the desired width just below half. Its complementary interval above half is also excluded because the complement of a proper path subset is a proper subset. Every physical divisor near half is a union of paths. The forbidden-set statement is for nontrivial proper divisors. Thus the ordinary sum of the perturbation vanishes there, and the smoothing neighbourhood absorbs the difference between dyadic and individual logarithms. For any fixed positive surviving fraction the surplus can reach \(\exp(-K_d L/(h\log L))\) at the same cap. The cap-uniform upper theorem rules out a fixed removed fraction at surplus exceeding a sufficiently large multiple of \(h\), leaving a large open range between these estimates.

The proof compares residual permutations of the same histories and uses only the dominating unsigned physical measure. The length bound therefore has no factor depending on the much larger number of original points before contraction. The archive supplies the earlier quadratic construction and its additional bilinear ranges in the model directory.

## Why a correction supported on a small cycle needs a large norm

Let a hard-floor correction \(H\) have \(H((1))=1\), zero ordinary residual rows below \(\gamma\), and all its nonzero composite profiles contain a coordinate in a Borel set \(I\subset[\eta,b]\). Assume \(b<1\). Write \(J=\int_I dv/v\). For each integer \(m\ge0\) with \(mb<\gamma\), \((m+1)b<1\),
\[
 \|H_+\|_\infty\ge \eta\,(m+1)!\,J^{-m-1}\quad(m\ {\rm odd}),\qquad
 \|H_-\|_\infty\ge \eta\,(m+1)!\,J^{-m-1}\quad(m\ {\rm even}).       \tag{3}
\]
The quantitative argument uses only the ordinary rows. If \(J=0\), these conditions are inconsistent.

Let \(Z\) count the coordinates in \(I\). Marking \(j\) such coordinates and using the ordinary row gives \(\int H\binom Zj\,d\nu_1=0\) for \(0\le j\le m\). At \(Z=0\) only the prime contributes. The alternating binomial sum through \(m\) is zero for \(1\le Z\le m\) and equals \((-1)^m\binom{Z-1}m\) at \(Z>m\). Consequently
\[
 \int_{Z>m}(-1)^{m+1}H\binom{Z-1}m\,d\nu_1=1 .
\]
Use \(\binom{Z-1}m\le\binom Z{m+1}\) there. Mark \(m+1\) coordinates in the floor-restricted baseline, whose remaining mass is at most \(1/\eta\) since the residual total is positive. Its integral is bounded by \(J^{m+1}/(\eta(m+1)!)\). This proves both one-sided estimates.

In the companion's correction with \(M\) odd, take \(I=[1/M-\xi,1/M+\xi]\), \(\xi=1/(10M^2)\). A fixed point supplies a physical cycle in \(I\); all factors exceed the lower endpoint. Then \(J\asymp1/M\). Taking consecutive even and odd \(m=M/2+O(1)\) below the ordinary level gives, separately for each sign,
\[
       \log\|H_\pm\|_\infty\ \ge\ (1-o(1))M\log M.
\]
The companion's \(O(M\log M)\) upper bound on the logarithm thus has the correct order for each sign of such a correction. Already on the permutation group, a class statistic supported on the full cycle and states with a fixed point has the one-sided lower \((m+1)!/M\) at the corresponding parity. The same test uses \(\mathbb E\binom Z{m+1}=1/(m+1)!\) for the fixed-point count in a uniform permutation. The continuous narrow-bin penalty gives the larger physical bound. These estimates apply to the correction architecture; the complete prime-free model can spread both signs over other shapes.
