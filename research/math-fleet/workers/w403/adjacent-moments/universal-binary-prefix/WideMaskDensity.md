# A density bound beyond the narrow window

Fix integers \(17\le g\le R\). Choose \(T\) uniformly among all sets of exponents that contain \(R\) and are contained in \([R,3R-g)\). Then the fraction admitting any finite ordinary support \(S\) with \(W_1(S)=W_3(T)\) is at most
\[
 \min\left(1,\ 8\exp\left(-\frac{(g-1)^2}{144R}\right)\right).
\]
There are no adjacency or cardinality assumptions. Thus for every fixed \(0<\epsilon<1\), the possible collision fraction decreases exponentially even for \(\max T<(3-\epsilon)R\). This includes source supports wider than the registered narrow case \(\max T<2R\). The earlier W403 AllTranslations theorem already proves qualitative exponential decay simultaneously over every positive translation. The result here supplies a separate finite single-shift inequality, with an explicit dependence on the width deficit \(g\), obtained from the cubic-prefix formula.

Use the notation of the [four-block prefix proof](FourBlockPrefix.md). Let \(M=2^R\) and \(A=A_0+MZ\), where \(A_0\) is uniform among odd residues in \([0,M)\), independently of the high part \(Z\). To see which high-word distributions are needed, let \(u=(3A)\bmod4M\). The ordinary low marks include
\[
 R+\operatorname{bits}(3A_0\bmod M).
\]
Their low normalized word is uniform among the odd \(R\)-bit masks, since multiplication by three permutes the odd residues.

The later forced marks include \(2R+2+\operatorname{bits}(G/4\bmod 2^{R-1})\). The formula for \(G\) in the four-block proof gives
\[
 G/4\equiv D(A_0)/4+
 \left\lfloor\frac{3Z+\lfloor3A_0/M\rfloor}{4}\right\rfloor\pmod{2^{R-1}}. \tag{1}
\]
Indeed the weighted elementary sums \(e_2(A),e_2(A_0)\) are congruent modulo \(M\). The same holds for \(e_2(u),e_2(3A_0)\) because their masks have identical low \(R\) positions. The coefficients 12 and 2 therefore make the discrepancy a multiple of \(2M\) before division by four. The remaining term is \((3A-u)/(4M)\), yielding (1).

For each fixed \(Z\) the integer added on the right in (1) takes at most two consecutive values, since \(0\le\lfloor3A_0/M\rfloor\le2\). Each fixed translation of \(D(A_0)/4\bmod 2^{R-1}\) is a permutation of the \(2^{R-1}\) odd-mask inputs by the four-block proof. Thus the probability of any specified event for this later word is at most twice its probability for a uniform \((R-1)\)-bit mask, conditionally on every \(Z\) and hence also unconditionally.

## Counting the forced marks

Let \(c_1,c_2\) denote the numbers of marks in the two displayed sets and \(n=|T|\). Their respective uniform reference means are
\[
 \mu_1=(R+1)/2,\quad \mu_2=(R-1)/2,\quad \mu_T=(2R-g+1)/2.
\]
For \(c_2\), the uniform reference is used only with the factor-two domination above. The reference surplus is \(\mu_1+\mu_2-\mu_T=(g-1)/2\).

Let \(L_1,L_2,L_T\) be the corresponding exponent sums and \(\lambda_1,\lambda_2,\lambda_T\) their uniform reference means. The ordinary ranges are \([R,2R)\) and \([2R+2,3R]\), with exponent \(R\) required. The source range \([R,3R-g)\) also has \(R\) required. Consequently
\[
 2(\lambda_1+\lambda_2-\lambda_T)
 =\sum_{e=3R-g}^{3R}e-4R-1
 \ge 2R(g-1)-1.
\]
If both ordinary counts are at least their reference means minus \((g-1)/8\), and \(n\) is at most its mean plus that amount, then \(c_1+c_2-n\ge(g-1)/8\ge2\). If the same three one-sided inequalities hold for the exponent sums with allowance \(R(g-1)/4\), then \(L_1+L_2-L_T\ge R(g-1)/4-1/2>0\).

Under these six conditions the forced ordinary term is at least \((n+2)!\,2^{L_T}\), which exceeds \(W_3(T)\) by the elementary leading-term estimate in the four-block proof. A collision therefore requires a failure of at least one of the six conditions.

## The finite tail estimate

For independent fair bits \(b_i\) and nonnegative weights \(w_i\), either one-sided deviation by \(t>0\) of \(\sum_iw_i b_i\) from its mean has probability at most \(\exp(-2t^2/\sum_iw_i^2)\). Indeed each centered exponential moment equals \(\cosh(sw_i/2)\le\exp(s^2w_i^2/8)\), from the even power series or by integration of \(\tanh y\le y\). Multiplication and the exponential Markov inequality with \(s=4t/\sum_iw_i^2\) give the stated bound. A required bit contributes no deviation.

All three uniform reference models have at most \(2R\) variable bits, with individual weights at most \(3R\) for exponent sums. Hence each single count tail is bounded by \(\exp(-(g-1)^2/(64R))\), and each exponent-sum tail by \(\exp(-(g-1)^2/(144R))\). Use a factor two for each later ordinary-word event, and a factor one for each of the other four. The union bound gives the claimed coefficient eight, with no independence requirement between source and ordinary words.

Run `node verify_wide_density.js` to check the exact conditional high-word identity, maximal multiplicity, reference surplus and deterministic implication. The finite fixture complements the uniform proof. Both it and the proof use the same positive-exponent convention as the registered A359795 reduction.

- [Earlier W403 decoder and quadratic isometry](https://github.com/tharunekam/math-work/blob/263b8d98bfd68d486dcb973565675e941d51b4e7/research/math-fleet/workers/w403/adjacent-moments/mask-distribution/MaskDistribution.md)
- [Earlier kernel-checked quadratic valuation law](https://github.com/tharunekam/math-work/blob/b9e994d6138ee56530f138eaf16cb6df3c793b89/research/math-fleet/workers/w403/adjacent-moments/mask-distribution/QuadraticIsometry.lean)
- [Earlier W403 density theorem simultaneous in all translations](https://github.com/tharunekam/math-work/blob/ca9962d8435fd44e5f20ad82b70f2388ca8a3700/research/math-fleet/workers/w403/adjacent-moments/mask-distribution/AllTranslations.md)
