# Unequal physical capacities near the balanced active-diagonal region

Let t=s/3 lie in [1/12,1/9] and write E=sum_i |t_i−t|. Every finite
physical graph of the six-landmark configuration and minimum degree at least
one third has a strict sparse half when E≤1/20000. The original (unequal)
degree lower bound is the hypothesis, and all final energies below use the
original weighting. The proof gives an upper bound of 1994/100000.

The quantity h=1/3−s is nonnegative on this interval. Rescale within each
class to balanced outer mass t and internal mass x=1/3−2t, preserving all
normalized class densities. The L1 change is 3E: each of the two outer
masses at i differs by |t_i−t|, and x_i−x=t_i−t. At these small deviations
the nine classes are nonempty. Write η=3E/2 for the total variation. After
rescaling, every vertex has degree at least 1/3−η. Any true half constructed
at the new weights gives a true original half costing at most 3E/4 more:
clip the half and refill at most η lost mass, charging at most half per
unit of new mass. This use of a relaxed degree floor is needed.

When at most one diagonal is active, the two complete verticals give the
old selector B=t/6 at the balanced surrogate. Suppose two diagonals are
active, and m is the larger of their average vertical densities. The
original dichotomy gives each active vertical density at most t_i/x_i.
The difference from r=t/x is h(t_i−t)/(x x_i) and h≤x_i. Therefore
m≤r+E/x≤r+9E. The rescaled degree inequalities in the two active phases are

    p+q_i ≥ 1+2r(1−m)−η/x.

The argument of C6-balanced-active.md works with
U'=1−4r(1−m)+2η/x. In detail p≥1−U' still follows from summing the two
degree inequalities and subtracting p+q_1+q_2≤2, and q_i≥(1−U')/2+(1−p).
For 0≤U'≤1 these are exactly the two facts used by the weighted-neighborhood
construction. For U'>1 the elementary complete-pair cost ≤x²/2 already
bounds its square-root term. The bound C makes no degree assumption at the
surrogate and remains valid. The rational verifier uses the upper estimate
U'≤1−4r(1−m)+27/20000, together with m≤r+9/20000. It certifies C or D
at cost at most 199/10000 and after transport at most 319/16000.

It remains possible that all three *actual* diagonals have edges. When h>0,
every nonisolated vertex of A_i or B_i has degree at least h in its local
outer diagonal: for any of its diagonal edges the two outer local degrees
sum to at least x_i=t_i+h and each is at most t_i. Every weighted vertex
cover of this nonempty bipartite graph has mass at least h. Indeed, all
nonisolated A_i have mass at least h by choosing an incident B_i vertex;
a cover missing any of those A_i must include its entire B_i neighborhood
of mass at least h. The vertical nonneighbors of each X_i vertex form
such a cover, so it loses at least h of vertical mass. A top P⁺ vertex
in a fully active system has no incoming edges (equality in the cyclic
order would make the incoming source vertically complete). Its degree is
at most 2t_i−h+x_{i+1}, proving h≤t_i−t_{i−1}≤E. The same final inequality
holds trivially for h=0.

Thus when all three diagonals are active, 1/9−t=h/3≤E/3. Compare directly
to the equal-nine-type weighting t_0=x_0=1/9. The L1 discrepancy from
the already balanced surrogate is 12|t−t_0|, giving total L1 at most 7E
from the original. The old independent two-witness estimate at the
equal-nine-type point did not use any degree lower bound and is 283/14256.
After transport the result is at most 283/14256+7/80000<1994/100000<1/50.

The exact proof of the two-active case is provided by verify_c6_near_balanced.py
and c6-near-balanced-replay.json. This entire unequal band joins the previous
degree-free perturbation band at t=1/9.
