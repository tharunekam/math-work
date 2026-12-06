# Permanent minimum from order 550

For every n ≥ 550 and every permutation f of the positive path distances with f(0)=0, put D_ij = |i−j|, A_ij = f(|i−j|), and q = Σ_d (f(d)−d)²/n². Then log(per(A)/per(D)) ≥ q/256. Equality of the two permanents forces f to fix all the distances present in the matrix.

The previously archived cutoff-600.md covers n ≥ 600. For 550 ≤ n < 600 use the following cases, whose verified ranges extend through 699.

* For a nonidentity permutation, q ≥ 2/699² > .000004. For q ≤ .011, convex-cauchy-small.md retains the actual first derivative of the permanent at the natural scaling. The paired Gaussian moments are convex along the real segment, while Cauchy estimates control the remainder on a complex circle. The rational replay covers 160 closed cells; at its least favorable endpoint the adverse logarithmic factor is at most 1.1271722, below the budget 1.1388207.
* For .011 ≤ q ≤ .018, finite-schatten-medium.md gives a lower bound 1.1949969 and a natural upper bound 1.194415108.
* For .018 ≤ q ≤ .171, reverse-holder-medium.md gives 1.1978624 against 1.195837082.
* For q ≥ .169, capacity-finite-ladder.js proves the gap with the finite scale calibrations in cutoff-600.md.

The identity has q=0 and equal permanents. Reproduce the new small-displacement computation with `node convex-cauchy-small.js`. The whole range result is a paper proof with exact scalar certificates. The remaining unrestricted dimensions are 21 through 549. The full problem's Lean verdict is pending.
