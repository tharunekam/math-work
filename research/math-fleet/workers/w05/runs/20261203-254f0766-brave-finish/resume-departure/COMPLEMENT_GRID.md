# Complementary dyadic grid bound for an arbitrary coin pair

Paper argument, 3 December 2026. This is a necessary condition, not a proof of mo-489584. Dependencies are stated explicitly. No Lean verification is claimed for the new argument.

Assume that S consists of positive integers, every total has a unique shortest multiset, gaps of S are unbounded, and all powers of two through B=2^k are in S. Write f(n) for the minimum number of coins. Let X,Y be actual coins with B≤X<Y and 0<d=Y−X<B. Let P≤B be any power of two strictly greater than d, Q=2^v the lowest set bit of d, c=P−d, h=wt(c), and Z=X+P. Then

    f(Z+tQ) ≤ h                    for all integers t≥0.

We use the previously reported AnyPairTail.pair_tail only when Z is a coin. That result states that for two actual coins B≤U<V at distance e<B, all f(V+t lowbit(e))≤wt(e) for t≥0. Since Q divides P and P/Q is even, the lowest bit of c=P−d is Q. If Z is a coin, apply the existing result with U=Y and V=Z.

Suppose Z is not a coin. Write m=log₂(P/Q). Since 0<c/Q<2^m we have 1≤h≤m, so Q·2^h≤P. Suppose t≥0 is the least index with f(Z+tQ)>h. If t>0, appending the coin Q at the preceding index proves f(Z+tQ)=h+1. For t=0 the bound f(Z)≤2 and h≥1 give the same equality. For every i≥0 with 2^i≤t and Q2^i≤P, uniqueness forces Q2^i into the optimum at Z+tQ. Indeed the predecessor indexed t−2^i has rank at most h, and appending this coin attains the optimum of size h+1.

If t≥2^h, these forced coins include the h+1 distinct powers from Q to 2^hQ. Their sum is 2^{h+1}Q−Q≤2P−Q<Z+tQ, since X≥B≥P. This is impossible for an optimum of cardinality h+1.

We now have 0≤t<2^h. Paying with X, P and the Q-scaled binary expansion of t shows that wt(t)≥h−1. (The two entries X,P may coincide, which is allowed.) The following exhausts the possibilities.

* If t=2^{h−1}−1, two different (h+1)-coin representations of Z+tQ are X, P and the binary digits of t scaled by Q; and Y, the binary digits of c−Q, and 2^{h−1}Q. Both are valid because c−Q<P and c−Q clears exactly the lowest bit of c. The second contains Y>X≥P and the first contains nothing above X. Both would be shortest, contradicting uniqueness. This includes h=1 and t=0.
* If t=2^h−1, the h low grid powers through 2^{h−1}Q are forced, so the single remaining coin has value Z. This contradicts Z outside S.
* Otherwise t=2^h−1−2^i for 0≤i<h−1. The leading bit of t is still at index h−1, so all the same h powers are forced. The remaining single coin C=Z−2^iQ would give two different two-coin representations Z=X+P=C+2^iQ, since 2^iQ<P and C>X. As Z is not a coin, this contradicts uniqueness at Z.

Hence the asserted grid bound holds. In the case Z outside S, the proof used only unique shortest representations and the binary powers, not an independent difference-count theorem or the gap assumption.

## Consequences

Choose P to be the smallest power of two strictly greater than d, and put m=log₂(P/Q). In the m bits above the Q-unit, d/Q is odd, so wt(P−d)=m+1−wt(d). The original forward bound for X,Y and the result just proved give, for all t≥0,

    f(Z+tQ) ≤ min(wt(d), m+1−wt(d)) ≤ floor((m+1)/2).

Here Z is in the same Q-grid as Y and is later. For arbitrary n≥Z one can add the binary digits of (n−Z) mod Q to this upper bound. Thus a single odd pair difference imposes the bilateral bound on the whole integer tail. The previously proved impossibility of an entire arithmetic progression of ranks at most two implies min(wt(d),wt(P−d))≥3 for any such pair.

In the previously studied stabilized-gcd-one branch with eventual rank H off a set of zero upper Banach density, each fixed infinite arithmetic progression contains arbitrarily large rank-H totals. Consequently min(wt(d),wt(P−d))≥H for every such coin difference, including differences between initial high coins. This implies bit_length(d)−v₂(d)≥2H−1. The finite initial maximum k need not equal H. Neither conclusion alone bounds the distance between consecutive later denominations.

Public source for the preexisting forward bound and order-two obstruction is the ongoing work of @umbrelllllllllllllla summarized in coin/resume-browser/live-brief-20261203T1330.txt (notes dated 2026-12-03T09:00 and T12:02). The full conjecture remains open.
