# Simultaneous small slopes at every sublinear rank window

Let m=2^j and consider the rank shell [m/2,m] of an integer B₃ enumeration. Fix η,D>0 and 0<δ≤1/2. Inside the shell consider all half-open rank intervals [i,l) with

    1≤l−i≤δ m,      a_l≤D m³,      a_l−a_i ≥ η(l−i)m².

Let X_j(δ) be their union as a set of integer ranks. For every σ,p>0 there is δ₀>0 such that, whenever δ≤δ₀, the exponents with |X_j(δ)|≥σm have upper Banach density at most p. Uniformly for arbitrary integer B₃ rows, the same proportion bound holds on all sufficiently long finite bands, with an arbitrarily small allowance for the initial scales in the band.

In particular, for any δ_m→0 and every σ>0, the exponents with |X_j(δ_m)|≥σm have upper Banach density zero. This controls the maximum over *all* choices of interval length and location around each rank, simultaneously. A hypothetical cubic-deadline enumeration therefore has nearly every rank outside **every** such interval, throughout nearly every dyadic shell, even for cutoffs like δ_m=1/log log m.

## Selecting actual contact points

If the union covers σm ranks, greedily take a longest remaining interval and remove it and every interval meeting it. The chosen rank intervals are disjoint. Each removed interval has length at most that of its chosen intersecting interval and lies in its threefold enlargement. Thus the selected intervals have total rank length at least σm/3.

From each selected [i,l) take the q=l−i actual row entries a_i,...,a_(l−1). The associated half-open physical intervals [a_i,a_l) are disjoint, have length at least η q m², and each carries q selected points. An arbitrary physical bin of length wm³ has at most two partially intersecting selected intervals. They contribute at most 2δm points altogether. The intervals wholly contained in the bin contribute at most wm/η points by adding their disjoint lengths. Consequently every bin of normalized width w has histogram height at most

    1/η + 2δ/w

under the normalization of the selected counting measure by 1/m. Choose the finite resolution J from EffectiveSparseContacts.md for retention σ/3, support cutoff D, histogram ceiling 1+1/η, and the desired contact density p. Choose δ₀≤2^(−J−1). Then every indicated scale meets the histogram test at every required resolution; the finite contact theorem gives the conclusion. For δ_m→0 only finitely many early scales fail this choice of δ₀. All picked values come from the original row, so the argument neither translates shells independently nor assumes that the values vary smoothly inside a selected interval.

## Every mesoscopic difference has the same moment transition

Assume a_i≤Di³ on the ranks under consideration. For an arbitrary choice of integers q=q_m≥1 with q_m/m→0, sample i uniformly from the m/2−q+1 integers m/2≤i≤m−q and put

    V_i = (a_(i+q)−a_i)/(q m²).

For every fixed η,σ>0 the exponents with Pr(V_i≥η)≥σ have upper Banach density zero. Indeed all such starting ranks lie in X_j(q/m), and m/2−q+1≥m/3 for large m. The assertion permits different q at every shell, and the maximal result above also permits a rank-dependent choice of q.

At all sufficiently large shells q≤m/8. Each interior gap with index in [m/2+q,m−q−1] is counted exactly q times in the sum of the increments over all admissible i; every other gap is counted at most q times. The interior spans at least m/4 consecutive entries, hence has diameter at least (m/4)³/18 by B₃. Thus 1/1152≤E V_i≤3D uniformly for large m. Combining concentration in rank with this mean bound gives, in upper Banach-density sense,

* E min(V_i,G)→0 for each fixed G,
* E V_i^p→0 for 0<p<1,
* E V_i^p→∞ for p>1, and E Φ(V_i)→∞ whenever Φ is nonnegative and Φ(t)/t→∞.

The estimates for moments are the cutoff arguments in GapMomentTransition.md. In particular, replacing single gaps by averages of arbitrarily many successive gaps, even almost a full order of magnitude m on the rank scale subject to q/m→0, does not restore uniform integrability of these cubic-density increments.
