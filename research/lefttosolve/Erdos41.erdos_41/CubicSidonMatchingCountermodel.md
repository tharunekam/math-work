# A coefficient-two Sidon countermodel with purely diagonal translated gaps

There is a strictly increasing infinite Sidon row A={a_n:n≥1} satisfying

    2n³−n² ≤ a_n ≤ 2n³

and having arbitrarily long consecutive intervals of positive differences carried exactly by disjoint pairs of consecutive ranks. With J any prescribed positive length, one of its stages gives T and disjoint indices i_j for which T+j=a_(i_j+1)−a_(i_j), 1≤j≤J. Each difference has this single representation, and all other origins have degree zero in that full offset interval. The initial ten sites can be fixed to

    1, 12, 45, 112, 225, 396, 637, 960, 1377, 1900.

They are Sidon and already contain the six-distinct collision 112+637+1377=1+225+1900=2126. This is a countermodel to specific necessary conditions below, not a B₃ construction.

## Uniform interval estimates

Write I_n=[2n³−n²,2n³]. For any row choosing a_n∈I_n, all physical differences at ranks i<j dominate j³−i³. Indeed j³−i³≥j², so 2(j³−i³)−j²≥j³−i³. Thus its M(L)−1 and its G(H) are bounded by the counts for n³, even counting all positive pairs with multiplicity. The former is at most L^(1/3). A contributing pair of rank difference s has s≤H^(1/3) and smaller rank i≤sqrt(H/(3s)), by the expansion of (i+s)³−i³. Hence G(H)≤(2/sqrt(3))H^(2/3). If M(L)≥2 then L≥7. Weighted arithmetic-geometric mean and L^(1/3)≤L/7^(2/3) show

    (M(L)−1)(G(H)+1) ≤ L+2H

for every L,H≥0, including distinct widths. Thus this row satisfies the unshifted global product and all its rank-allocation consequences in [GlobalShortRankSpanAllocation.md](GlobalShortRankSpanAllocation.md).

For every translated integer interval S=[T,T+H], write d_i=|(a_i+S)∩(A∖{a_i})|. Each pair of distinct target sites at common origin has mutual separation at most H and admits at most M(H) origins, since the two translates of −S intersect in an interval of width at most H. Consequently

    Σ_i d_i(d_i−1) ≤ 2 M(H) G(H) ≤ 4H.

For H<7 the product vanishes. Otherwise the above cubic estimates give 2M G≤(4/sqrt(3))(1+H^(−1/3))H≤4H. Sidonicity adds Σd_i≤H+1, so all translated interval square bounds in [ArbitraryOffsetPaletteMoments.md](ArbitraryOffsetPaletteMoments.md) and their mixed-interval Cauchy/Hölder consequences hold. Its normalized increment on any fixed rank ratio t converges to 2(1−t³). Accordingly it satisfies the unshifted inverse-square-root and reciprocal first-moment budgets as well, since I/sqrt(2)<sqrt(6) and ∫₀¹ dt/[2(1+t+t²)]≤1/2.

The stronger free-anchor inequality from that same palette theorem fails: on a planted interval of size J all d_i are zero or one, so the second factorial moment is exactly zero, while G=J. Choose F to be the sites in a densest interval of width J, with |F|→∞ as J increases. The B₃ free-anchor bound would give (|F|−1)J≤2|F+[T+1,T+J]|≤4J. The contradiction exhibits the discarded contribution exactly. Accumulation at distinct origins is invisible to every factorial moment test on this window. The construction does not establish the full palette inequalities for noninterval offset sets.

## Greedy construction

All forbidden new sites of a Sidon row, when added strictly above the old maximum, have the form x=a_j+a_l−a_k with k<j≤l. Indeed only the comparison x+a_k=a_j+a_l is new; two pairs containing x cannot collide unless the old points match, and 2x is greater than every old pair sum. For x∈I_i or x∈I_(i+1), and all old ranks below i, any contributing l must exceed i/2: otherwise a_j+a_l≤4(i/2)³<i³≤x. Consecutive old sites at rank l≥i/2 have separation at least 5l²+4l+1>i², from their two allowed bands. Thus for fixed (j,k), at most one l contributes when x ranges over any interval of length at most i².

During ordinary extension at rank i there are at most binomial(i−1,2) exceptional points. To reserve a future difference interval D=[T+1,T+J], forbid all additional x−a_m∈D, costing at most (i−1)J choices. Choose the upcoming base N so large that

    N ≥ 10^6(J+1)² + (previous last rank+1)²,    T=2((N+1)³−N³).

This puts T beyond all existing differences. Also if i<1000(J+1), then 2i³<T, so reserving D costs nothing at these early ranks. Otherwise the combined exceptions are less than i², and an admissible ordinary extension exists. Continue to rank N−1.

For j=1,…,J prescribe a pair of fresh sites x,y=x+(T+j) at the two ranks i=N+2(j−1) and i+1. The feasible interval for x is I_i∩(I_(i+1)−(T+j)). Its two right endpoints differ by at most i²/100 because |2((i+1)³−i³)−T−j|≤24NJ+24J²+13J and N≥10^6(J+1)². Both widths are at least i², leaving more than 0.99i² integer candidates.

For either x or y the preceding one-choice-per-(j,k) argument applies, since x and y each range over a translated interval of width at most i². There is a genuine saving beyond the naive sum of the two triangular counts. Old j≥9i/10 and k≤i/4 are excluded: 2a_j−a_k≥(4·0.9³−2·0.25³)i³−2i²>2(i+1)³ at these ranks, whereas a_j+a_l−a_k≥2a_j−a_k would have to lie in one of the candidate bands. There are at least i/12 choices of such j below i and at least i/5 choices of k. Thus the two ordinary Sidon restrictions together exclude at most 2binomial(i−1,2)−i²/30 candidates.

The new/new comparisons also have an explicit count. The equality x+a=y+b is excluded because the prescribed difference d=T+j has been reserved from all previous pairs, including earlier planted pairs at different offsets. The only possible equality of a double-new pair with a single-new pair is 2x=y+a, excluding at most i−1 values of x. Every double-new sum exceeds all double-old sums. Finally, accidental differences from x or y to an old site in D forbid at most 2(i−1)J additional values. Altogether fewer than 0.98i² sites are forbidden. Choose any remaining x, insert x,y, and keep the interval reserved for all future insertions through this planting stage.

Once the J pairs are complete, continued Sidonicity itself prevents any later duplication of their J differences. Repeat in increasing disjoint rank stages with J→∞, continuing ordinary extension between them. This proves the asserted infinite construction with an exact coefficient-two cap.

The [native replay](verify_cubic_sidon_matchings.js) independently constructs three finite samples, checks every unordered pair sum and tests all positive differences for unwanted representations in each target interval. The largest [receipt](receipts/cubic-sidon-matchings.json) checks 441,330 distinct unordered pair sums and a complete 20-label perfect matching between consecutive ranks, while preserving the displayed initial six-distinct collision.
