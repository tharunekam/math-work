# Unrestricted distance-band permutations at orders 125 through 139

Let D have entries |i−j|. Let A replace these distances by an arbitrary permutation f of 1,...,n−1 and retain zero diagonal. Set L=Σ(f(d)−d)² and q=L/n². At each order 125≤n≤139, the calculation gives

    log(per A / per D) ≥ q/256.

In particular, the inequality is strict for every nonidentity f. The least nonzero q is at least 2/139². The previous order-140 result applies beyond this interval. The separate finite result covers orders through 21.

## Replay

Run `node cutoff-125.js natural-profile/profile.json` in the W853 asymptotic directory. The independent inputs include the signed tagged natural-minor table for orders 125 through 169 at revision 7f322bd836740ce2fab8c0e41d369c8be53c09b1. This is an exact integer and rational verifier. Floating-point iteration supplies trial natural scales whose residuals and consequent enclosures are checked. The displayed decimal summaries have lower precision than the comparisons.

The small interval covers .000010≤q≤.009 with 223 cells and the analytic difference estimate of the previous paper. The least margin after the logarithmic conversion exceeds .04909. The new comparison to the natural expansion covers .009≤q≤.030 in 140 cells. Its least adjusted ratio exceeds 1.0009996. The absolute lower bound then covers .030≤q≤.146 with 211 cells. Its least adjusted lower bound exceeds 1.2040698, while the natural upper bound is below 1.2014911. The capacity argument covers q≥.146, starting from the universal scale floor for q≥.480. The overlapping capacity estimates also supply a lower coefficient of 1.238 for .004≤q≤.146.

## Raw-scale forcing

Write a_i=n u_i(0), the natural scaling coordinates. Let r denote the row sums after applying these scales to the perturbed distances. Put P_d=Σ_{e≤d}(f(e)−e). These quantities are nonnegative and ΣP_d=L/2. The vector G_d has ith entry a_i times the difference between the sums of a_j on the distance-d and distance-(d+1) sites from i. Summation by parts gives n²(r−1)=Σ P_d G_d.

The program raw-prefix-gram.js verifies the Gram matrix of these columns. Its diagonal plus the positive part of the single reflected partner's entry is at most 34. Here the reflected partner index is n−1−d, and a fixed point contributes only its diagonal. Every other off-diagonal entry is at most 200/n. Bound a reflected pair by 2P_d P_e≤P_d²+P_e². The linear-interpolant Nash bound in nash-prefix-square.md now yields

    ‖r−1‖₂² ≤ 34[.221 q(q/n)^(2/3) + q/(6n²)] + 50q²/n.

For the finite check, each Gram coordinate is rounded on a 10⁻⁴ grid. The actual coordinate differs by at most two units. The program therefore adds 2(‖G_d‖₁+‖G_e‖₁)+4n in integer units before comparing a dot product. Absolute magnitudes of all partial dot products are below 2⁵³, directly from n≤139 and the bounded scale coordinates. The raw row second moment is also bounded by the grid-based assignment dual with both scale ratios fixed at one. Its upper bounds are .445, .465, .540 and .620 at q≤.145, .180, .350 and .480 respectively. Centering at the true row mean only improves its variance. These two inputs strengthen the preceding even-resolvent continuation.

## Anchoring the paired terms

Let B denote the signed deviation of the stochastic matrix from the constant matrix and B₀ the corresponding natural matrix. Write F(B)=per(S)/(n!/nⁿ). Through degree r the part consisting exclusively of doubled cycles is Σ_j A_{2j}(n)d_j(B), where A_m(n)=n^m/(n)_m. All d_j are nonnegative. They are the coefficients of det(I−zB²)^(−1/2). Their lower bounds for the perturbed matrix follow the signed trace and odd-sector estimates of the preceding paper. For the natural matrix the upper recurrence uses tr(B₀²)≤.31120, tr(B₀⁴)≤.06526 and ‖B₀‖≤.501.

Subtract the full natural finite expansion. In a diagram other than the doubled cycles, the unchanged colouring cancels. The bivariate Wick coefficient bound in all-mixed-bivariate-wick.js retains every colouring containing one or more changed factors. Subtract these absolute differences and both high-degree tails. For each signed difference between a paired lower coefficient and the natural upper coefficient, multiply by A_{2j}(139) when positive and A_{2j}(125) when negative. This uses the monotonic decrease of A_m(n) with n. If the resulting bound on F(B)−F(B₀) is negative, divide it by the verified natural lower bound F(B₀)≥1.14. A positive bound can be weakened to zero. Multiplication by the lower polynomial for exp((1.238−1/256)q) then suffices. All 140 cells use r=20.

## Signed spectral tail

Separate the distinguished positive odd-sector eigenvalue of B. Its certified lower bound is b, its upper absolute bound is η, and every remaining absolute eigenvalue is at most ξ≤η. The latter combines the odd-sector Temple remainder, the possible negative excursion and the even-sector operator bound. Taking ξ=η is always admissible. For j≥2,

    tr |B|^j ≤ η^j + (‖B‖_F²−b²)ξ^(j−2).

An upper bound for tr|B| at j=1 follows from the existing positive covariance majorant. The trace recurrence for the coefficients of det(I−z|B|)⁻¹ bounds each omitted permanent term after multiplication by 2.72√k. signed-spectral-tail.js computes these bounds up to degree 57, outwardly rounded, and bounds the rest by a single-radius geometric series starting at 58. In the finite Wick convolution the unmatched cycles may likewise use the smaller of the original inflated one-radius bound and the distinguished-eigenvalue remainder. The actual matrix is real and symmetric throughout this argument. The complex-radius small-displacement bound retains its previous single-radius majorant.

The result gives a finite-dimensional mathematical certificate and a reproducible arithmetic verifier. The remaining unresolved unrestricted interval after joining the preceding packets is 22 through 124.
