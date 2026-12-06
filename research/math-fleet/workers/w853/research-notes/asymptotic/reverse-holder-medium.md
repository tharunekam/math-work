# Degree-specific row moments for medium displacement

For the order-\(n\) path distance matrix \(D\), write \(A_{ij}=f(|i-j|)\) for a permutation of its positive bands, \(\delta_d=f(d)-d,\ L=\sum_d\delta_d^2,\ q=L/n^2\). The following two uniform ranges satisfy \(\log(\mathrm{per}A/\mathrm{per}D)\ge q/256\).

| Minimum order | Inclusive displacement interval |
|---:|---:|
| 550 | \(.018\le q\le.171\) |
| 600 | \(.015\le q\le.200\) |

The proof retains the capacity gain, spectral cap, positive alternating-cycle coefficients and absolute Gaussian tail of signed-core-medium.md (fec1da113ef64ed21caec0a908153af1e400bf98). It changes the positive-excess graph bound and strengthens the lower estimate for the first trace. The exact numerical ledger uses degree 32 throughout.

## Natural constants and raw overlap

Use the 4096 scale profile and the finite natural calibration at abb9a345810cf8edb0119c979b1e83cde265ff55. The finite scale ratio versus the extrapolated linear profile is at most 1.00001139 for \(300\le n<700\). The large-order profile and natural-paired-newton.md (8f632e8d2271a854517a2656a821448db8e41e43) already cover \(n\ge700\). In the finite extension, reuse the latter note's exact second and fourth traces at 1024 midpoints; the per-coordinate quadrature error is at most \(707(N^{-2}+1024^{-2})/8\). The per-coordinate true scaling change costs at most \(.000025(1.000033)\) since \((1.00001139)^2-1<.000025\) and the raw row residual at \(N\ge550\) is below .000033. Thus the second trace remains in \([.30985,.31189]\), the fourth below .06720, and \(\|B_0\|_{\rm op}<.510\). With these inputs the degree-34 natural paired Newton bound is 1.195837082 from order 550 and 1.195568488 from 600. The earlier variance, scale-shape and row-input bounds apply by the finite calibration and algebraic profile checks. For the raw common overlap of \(H A H,\ H=\operatorname{diag}(a_i/n)\), the 256-square interpolation-shape.js integer grid at 3da53203 gives .310448048 at \((N,z)=(550,.171)\) and .307722587 at \((600,.200)\). These are uniform for \(n\ge N,\ q\le z\); combine them with the analytic common-overlap bound using their maximum. The odd test from signed-core-medium.md is recalibrated at the lower order; its numerator exceeds .00758 and its denominator is below .01541.

## A natural Frobenius dual test

With \(B_0=J-S_0,\ B=J-S,\ V=\mathrm{diag}(b_i/a_i)\), take \(T=V^{-1}B_0V^{-1}\). Positive semidefiniteness of \(B_0\) implies \(\langle J,T\rangle\ge0\). Since \(S=V(S_0+H E H)V,\ E=A-D\), and \(\langle S_0,B_0\rangle=-\mathrm{tr}(B_0^2)\),
\[
 \langle B,T\rangle\ge \sigma-\langle H E H,B_0\rangle,\qquad \sigma=\mathrm{tr}(B_0^2).
\]
The displacement form is \(2n^{-2}\sum_d\delta_d [R_d/n-d T_d/n^2]\), where \(R_d=\sum_i a_i a_{i+d}\), \(T_d=\sum_i a_i^2a_{i+d}^2\), with zero extension of \(a_i\). The natural scale is symmetric and unimodal: \(1/a_i=\sum_j |i-j|a_j/n^2\) is a symmetric convex sequence. Both autocorrelations are therefore nonincreasing for \(d\ge0\), by decomposing the original sequences into a positive combination of nested symmetric interval indicators. Moreover \(R_d-R_{d+1}\le(\max a)^2\) by summing only positive decrements in the shifted unimodal sequence, counting its drop to zero, and \(T_{d+1}/n\le\mathrm{mean}(a^4)\) by Cauchy. The adjacent decrease of the bracket is at most \(((2.56)^2+17.5)/n\). Summation by parts with the nonnegative prefixes of \(\delta\) of total \(L/2\) yields \(\langle HEH,B_0\rangle\le24.054\,q/n\). Finally \(\|T\|_F\le v_-^{-2}\sqrt{\sigma}\). Squaring the positive lower bound and discarding its final nonnegative square gives
\[
 \mathrm{tr} B^2\ge v_-^4(\sigma-48.11q/n).
\]
This test uses only the spatial variation of the unpermuted scale.

## Apply Hölder in opposite elimination orders

In the earlier inclusion-exclusion expansion, contract every degree-two chain of each positive-excess component exactly, keeping separate the isolated pure alternating cycles. Let \(K_\ell=|B^\ell|/\eta^{\ell-1}\) for a link of length \(\ell\), where the covariance certificate gives \(\|B\|_{\rm op}\le\eta\) and \(\|B\|_F\le h\). A loop in this contracted core has even original length at least two. In this argument a loop is a one-variable kernel. It can remain in the core.

Use independent uniform vertex indices. For each block of size \(a\ge3\), bound the row (and column) \(L^a\) norms of \(n K_\ell\) by \(U_a\) for all nonloop links, and bound the \(L^{a/2}\) norm of the single-variable \(n (K_\ell)_{ii}\) by the same \(U_a\) for any loop. Pick an arbitrary vertex elimination order. At a vertex of original degree \(a\), let \(t\) be the number of surviving nonloop links and \(j\) its number of loops. Hölder with exponent \(a\) per nonloop link and \(a/2\) per loop costs \(U_a^{t+j}\), uniformly in the remaining labels. This uses \(t+2j\le a\) and adds a constant-one factor if the reciprocal exponents sum to less than one. All incident links can then be removed. For the reverse elimination order, the two counts of \(t\) at this vertex sum to the number of its original nonloop edges; loops are counted once in each order. The geometric mean of the two valid graph bounds thus assigns exactly \(U_a^{a/2}\) to this vertex. This argument accommodates parallel edges and loops without any independence assumption about their values.

If the component originally has \(k\) edges and excess \(d\), its compressed kernel sum costs at most
\[
 n^{-d}\eta^{k-m}\prod_v U_{\deg(v)}^{\deg(v)/2},
 \qquad m=\tfrac12\sum_v\deg(v).
\]
Indeed the sum-to-average conversion contributes \(n^{\#v-m}=n^{-d}\) when the kernel links are multiplied by \(n\). The restored signed length contributes \(\eta^{k-m}\). Consequently the row- and column-partition generating recurrence uses block weight \(\eta\) at size two, and \(U_a^{a/2}N^{-(a-2)/2}\) at larger sizes \(a\). Weights from separate partitions multiply, since \(d=\sum_v(\deg(v)-2)/2\). For separate pure cycles, retain the previous mark-and-convolve factor \((1-\eta^2s^2)^{-(h^2/\eta^2-1)/2}\). Keep their actual paired lower coefficients separately and bound the Gaussian high-degree tail from 33 onward as in signed-core-medium.md.

## Certified moments

Write \(R\ge n\max_i\sum_j B_{ij}^2\) and \(F=\|B\|_F\le h\). A link of length at least two satisfies \(n\max (K_\ell)_{ij}\le R/\eta\), while the uniform row second moment of \(nK_\ell\) is at most \(R\). Thus its row \(a\)-th moment is at most \(R(R/\eta)^{a-2}\). For a loop, \(\mathrm{tr}K_\ell=\mathrm{tr}(B^\ell)/\eta^{\ell-1}\le h^2/\eta\) since the length is even. The square of its diagonal \(a/2\)-moment is bounded by \((h^2/\eta)^2(R/\eta)^{a-2}\). Both bounds are on the \(a\)-th power of the required norm.

For a length-one nonloop, decompose \(B=(J-VS_0V)-U E U\) with \(U=\operatorname{diag}(b_i/n)\). Write \(R_0=\max(1,1.78v_+^2-1)\), \(r_0=\sqrt{.4}+\sqrt{1.78}\max(1-v_-^2,v_+^2-1)\), \(D_E=M^2\sqrt q,\ r_E=M^2\sqrt{2q/N}\) where \(M=2.56v_+\). These bound the respective sup norms and row \(L^2\) norms of the two kernels scaled by \(n\). The latter perturbation norm follows because each distance occurs at most twice per row. Expanding the \(a\)-th power of the sum of the absolute values, using Cauchy for the term with one perturbation factor, gives the row-moment bound
\[
 R_0^{a-2}(r_0^2+a r_0r_E)+
 r_E^2\sum_{j=2}^a {a\choose j}R_0^{a-j}D_E^{j-2}.
\]
The checker takes the square root of the maximum of these three moment bounds to obtain \(U_a^{a/2}\), with outward rounding. The common finite-order factors, the positive cycle lower, the tail and the exact rational capacity comparison are then as in signed-core-medium.md. Run node reverse-holder-medium.js profile.json.
