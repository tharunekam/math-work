# Joining the balanced right arc to the connected physical region

For sufficiently large ranks on the \(2k\times2k\) board, \(F_k(u)=\mathbb E\exp(4kuC_k)\) is nonzero on
\[
             |u|\le1,\qquad \Re u\le160/281 .
\]
In particular this connected truncation passes the earlier spectral patch centered at \((1+i\sqrt3)/2\). Here the rank threshold is existential. The natural disk between the new vertical chord and a fixed first-pole cap has not been established by this proof.

Start with the complete physical region \(\Re u\le320/1049\) in dense_right_physical_segment.md. In \(v=2u\) coordinates the upper circular boundary of the new part is
\[
 v(t)=\frac{4t+2i(1-t^2)}{1+t^2},\qquad 5/32\le t\le5/16.
\]
Its endpoint is \((320+462 i)/281\). The right vertical edge runs from this point to \(320/281\) and its conjugate. The left vertical edge is the previously certified chord. The left and right terminal rays obey the actual physical convergence inequalities \(\Re T_*>0\), \(\Re((2-v)T_*)>0\). All comparisons on the new arc and chord follow from the data in the checked sources.

**Pressure and gluing.** Use the actual-denominator fixed point \(q=vAB/(1-vsA/X)\) of dense_right_pressure_continuation.md. For each spectral box certify the local fine-grid saddle using weighted derivative and residual bounds. Also compute the coarse-grid contraction on that same entire spectral box. Check cell by cell that the fine solution's a posteriori enclosure lies strictly inside the coarse solution's uniqueness ball, accounting for the different but nested spatial meshes. On every common endpoint of successive spectral boxes check that the prior coarse solution lies in the next uniqueness ball. At the first arc endpoint the norm is strictly below four, so the pressure rectangle previously proved through \(\Re v=5/8\) identifies this saddle. The chord's last ball also contains the conjugate solution at its real endpoint. This confirms the physically identified analytic saddle all the way around the paired boundary. The checker excludes the nonpositive real cut of \(E(0)\); on the upper boundary it requires either \(\Re E(0)>0\) or \(\Im E(0)<0\), and conjugation applies below. Together with \(\Re T_*>0\), the action formula in the original right segment gives the needed zero windings.

**Finite physical contours.** Use the curved quantile label path with \(b=z\beta\) in the bounded scalar range, and switch to the straight path where the complementary-gauge estimate is chosen. The one-site comparison from dense_right_tail_complementary_gauge.md gives the simple upper log
\[
 \log\bigl(z|T_*|(1+z|T_*|/2)\bigr)-z\min\{\Re T_*,\Re((2-v)T_*)\}
\]
at any real positive scale, and gives integrable decay for \(z\ge16\). For small scales retain the elementary \((z/8)\int[-\Re\beta]_+\) bound for the pair term; this allows either sign of the local differential. The finite-shell one-pair bound of the earlier segment is used when \(\Re\beta>0\). In addition, the real-valued empirical perturbation supplies the four-direction projection and quadratic remainder estimate of dense_right_tail_block_bound.md for one full spatial bin or two bins split at \(3/8\). A negative ordered time difference is allowed by the corrected within-cell recurrence in that proof. In the one-bin specialization the mass is one, there is no binary entropy and no mass optimization. In two bins all possible masses are enclosed with dyadic intervals; a depth-limit failure cannot be accepted.

**Scalar saddle.** Starting from \(z=1\), march in both directions over equal dyadic scalar cells, accepting a continuous central window as long as the joint scalar and empirical majorant has strict slack. For the positive-side scalar log curvature on a given cell it is valid to use its own greater endpoint \(h>1\) in \((h-1-\log h)/(h-1)^2\). Use the prefix derivative averages from the earlier segment. The unweighted checker uses \(C<2\), the relative-age constants of dense_right_physical_segment.md and DKW. The independent weighted checker uses \(C_A<1\) and the three Anderson–Darling Volterra envelopes of dense_right_age_anderson.md. In either case the last accepted cell sets the transition to tail checks. Every scalar from the transition to the finite infinite-tail comparison is covered by at least one strict upper bound. Exponential separation remains valid with the polynomial prefactors from bin counts. The joint Taylor, Gaussian determinant homotopy, and argument principle are unchanged, using only the already-verified left chord together with these new arc and chord computations.

**Inputs.** New sources compile against dense_right_outer_cert.cpp, dense_right_tail_point.cpp, dense_right_tail_two_bin.hpp and dense_right_pressure_cert.cpp. The one-bin projector is dense_right_arc_projection.hpp. The weighted central routine is dense_right_arc_ad.hpp. All interval and binary64 rounding conventions are the same as in the source notes. In particular shell endpoints are dyadic inside the central window, all real finite-shell endpoints are widened before enclosing the integrands, and all scalar nonzero margins use strict comparisons. The upper arc is covered by disks of guarded radius \((5/16)\Delta t\) in the rescaled unit driver parameter; the vertical radius is \((231/281)\Delta t\). Both follow from the parametrization above. The driver verifies exact interval tiling before linking the pressure branch.

The definitive weighted replay used one fixed executable throughout.
~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_extended_rect.cpp -o dense_right_extended_rect
python dense_right_extended_rect_cover.py
~~~
It returned success with 384 accepted initial cells, consisting of 128 arc cells and 256 chord cells. Every cell passed with 2048 spatial intervals and scalar subdivision parameter 128. The one-bin estimates sufficed in every case. The minimum post-debit Gaussian, tail and ray-cone margins exceeded 0.0021147, 0.00001697 and 0.7290, respectively. The minimum pressure overlap was 0.0281634898891. The complete cell log is dense_right_extended_rect_cover.log and complete standard output is dense_right_extended_rect_cover.out.
