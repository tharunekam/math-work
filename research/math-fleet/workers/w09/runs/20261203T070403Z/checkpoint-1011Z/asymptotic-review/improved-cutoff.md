# The anchor proof applies to every n ≥ 42,000

This strengthens the dimension cutoff in the reviewed argument by changing its good-donor conditions and its tail estimates. All classes, layers, orbit normalizations, and allocation rules are those derived in `audit.md`. The common upper-only donor has unconditional mass M>1/20 for n≥2501 by `occupancy-bound/strong-donor-event.md`. We prove that the coefficientwise inequality holds in **every layer** for n≥42,000.

## Donor geometry

Let n≥42,000 and call h central if .46n≤h≤.54n. Call a donor good when its upper occupancy statistics and its distinguished occupancy obey

    Z≥.02n,   Z+O≤.46n,   Z+O+T≥.55n,   2Z+O≥.502n,   K₀≤n/1000.

Here Z,O,T count upper boxes with 0,1,2 balls, respectively. The bottom h upper occupancies sum to 2h−2Z−O. For either class orientation, with w=2h−2t, their scaled exponents λ have slack

    hw−B_h(λ) ≥ 2h²−2h−2nh+.502n² ≥ .002n²−2n > n²/1000.

Thus even when b=nK₀>a we may delete Δ=b−a≤n²/1000 from the target. Its low entries have w≥.92n−2, so ceil(Δ/w)≤n²/(1000(.92n−2))+1 < .02n ≤ Z. Also Δ<hw and both a and b are below D−16n. The extreme deletion argument therefore proves normalized orbit dominance for every good donor and every central class, at every d≥D−16n. The displayed inequalities hold at the cutoff and thereafter by division by the indicated power of n.

## Probability of the good event

Put q=exp(−2). The four limiting means per n are q, 3q, 5q, 4q. The single-box TV comparison in the audit gives errors at most 14/n for each coordinate sum in this calculation. From 7.38<exp(2)<7.39 it follows that every one-sided expectation gap exceeds .038n. In the closest test this uses 4/7.39−14/42000−.502>.038.

Each of these four statistics is a sum of a nonincreasing function of the occupancy of each upper box, namely 1(k≤0), 1(k≤1), 1(k≤2), or (2−k)₊. An individual step in k changes each summand by at most one. Replacing one draw removes a ball in one box and adds a ball in another. The increments of the two summands have opposite signs, so the total replacement sensitivity is at most one. The bound remains true if one box is distinguished and uncounted. Bounded differences over r<2n independent draws therefore gives failure probability at most exp(−.038²n) per test.

The distinguished occupancy has binomial mean μ<2. Its exponential moment is at most exp(μ(exp(t)−1)), so for u=n/1000≥42 the elementary Chernoff bound gives P(K₀>u)≤(eμ/u)^u. Since 2e/u ≤ (11/2)/42 <16/121≤exp(−2), this is at most exp(−.002n). Altogether the bad-donor probability δ≤5exp(−.038²n).

Every noncentral h differs from its Bin(m,1/2) mean by at least .04n−1/2>.035n. Its two-tail probability is at most 2exp(−2·.035²n). Reserving a fraction of the entire LHS as in the anchor proof gives ε≤40exp(−2·.035²n). Hence

    δ+ε ≤ 45exp(−.038²n).

## Scalar mass

For 2≤s≤16n, the scalar hinge at 2n has call gap ≥n/50. Its normalized combinatorial factor is given in the audit. The fraction subtracted from 1 in each of the at most 16n factors is at most

    (2n−1)/(2n²−18n+1) ≤ 1.01/n.

Since −log(1−x)≤x/(1−x), each log factor is at least −1.02/n. The product is at least exp(−16.32)>exp(−17), including the empty product. Thus the normalized scalar excess is ≥exp(−17)/(100n³). It exceeds the normalized mass loss 45exp(−.038²n) whenever

    .038² n > 17+log(4500)+3log n.

At n=42,000 the left side is 60.648, and the right side is <59 because log(4500)<9 and log(42000)<11. The difference is increasing thereafter. The remaining good donors pay the entire demand of the central classes, in addition to the reserved mass that pays for the others. The layers s=0,1 vanish and the common upper-only donor covers s≥16n, as before. This proves all layers for every n≥42,000.

The companion `check_constants.py` checks the rational inequalities at the cutoff. The existing exact small-dimension results and partial layer theorems are separate. Extending this uniform proof further still requires control of the remaining dimensions.
