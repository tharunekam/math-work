# A common dyadic endpoint for two singleton parity rays

Let x_s(i) be the canonical singleton state and c_t=x_t(0). Compare the parity of white cells on a moving-right diagonal of depth t in the two length-m windows starting at ages t and t+1. The m−1 interior observations occur twice, so their two parities differ exactly when c_t differs from x_{t+m}(m). For m=0 both sides vanish.

For every k≥t>0, take H=2^k and m=H−t. At age H the triangular moving-right representation returns to its initial value through depth k. The initial value at positive depth t is white. Consequently c_t is exactly the XOR of these two physical ray parities. Ages t and t+p may use the same H whenever k≥t+p. This gives a paired-parity comparison equivalent to an actual lag-p mismatch.

In the moving-left coordinates of the W51 even-boundary theorem these windows correspond to anchors t−2 and t at successive starting ages. Their erasures may be compared on a genuinely common right-moving diagonal. Additional control is still required to force these two comparisons to disagree for every proposed onset and period. The shared dyadic horizon is exponential in the age; the identity alone is not an efficient algorithm for the center or a proof of nonperiodicity.

## A sharp linear horizon with a measured white endpoint

For any positive right-edge depth d, its bit changes from its current color within ⌈d/2⌉ updates at every starting time. If the depth-d bit stays constant through one update, the two preceding inputs must both be zero, since the update XORs their OR into the bit. A run lasting L updates therefore forces the depth-(d−2) bit to be constantly white for L−1 updates. At depth two the always-black endpoint rules out even one such update; depth one toggles every tick. Induction proves the upper bound. At the beginning of the actual orbit the site is west of the cone for every age below ⌈d/2⌉. It must be black at that age, so the bound is sharp for every depth.

For the positive age t, apply this result on the depth-t diagonal starting at t+1. Some duration 1≤m≤⌈t/2⌉+1 has a white terminal bit. Using that measured endpoint, the two window parities recover the center at t. The fixed dyadic horizon applies without a terminal observation; the linear bound uses the observed white bit. Neither result proves that any prescribed period eventually fails at site zero. No claim of priority is made for the diagonal run bound.

## The initial row determines the exact time of the first change

On the moving-right diagonal of depth d, the bit stays constant through n updates if and only if all 2n positions with depth in [d−2n,d) are white at the start. A constant run forces the two immediate neighbors to remain white for one fewer update. The reverse implication follows because both such shorter white intervals lie inside the given interval. Thus when the closest black bit to the east is at distance g, the first change occurs after exactly ⌈g/2⌉ updates. This applies to the characteristic starting at the physical center and expresses its first change in terms of the initial row alone.

## Why two separate linear waits do not give a common white time

For a general finite initial row in right-edge coordinates, let depth 0 and depth 2 be black and all other bits white. The outer bit stays black. Depths 1 and 2 each toggle at every tick because their update sees that black outer bit. Their initial bits differ, so they remain complementary forever. Neither individual linear run bound supplies a simultaneous white time for two rays. For the singleton, simultaneous dyadic returns are available from its special initial row.

The sponsor's `Rule30RightPeriods.lean` at `b388c9f17e1091323cd7f8d31d58ca67730a2c6e` already gives the dyadic row-restart theorem, the lower bound on right-diagonal periods via their initial white segment, and a descent for two adjacent all-white traces. The present argument isolates the iff for one diagonal, with either starting color and arbitrary starting time, and uses it to identify the first center-characteristic change exactly.
