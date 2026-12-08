# Six or more collinear sites and one off-line site

If k≥6 sites lie on one line and at least one site lies off that line, their union realizes **at least k+1 distinct positive distances**. Consequently the two-rare-distances conjecture holds for **every planar set contained in the union of two arbitrary lines**, with no hypotheses on angles, coordinates or radii. More generally it holds when n≥12 and at least floor(n/2) sites are collinear.

## Near-minimal differences on the line

Suppose k distinct collinear coordinates X and an off-line site p together realize at most k distances. Translate so that min X=0 and let h>0 be the second-smallest coordinate. The k−1 distances from 0 to the other sites are distinct. The positive differences x−h for x>h are also realized, so at most one of them can be absent from X. Thus X is the union of at most two finite, disjoint, consecutive runs with step h: the starts are 0 and at most one further point without its predecessor. When X has only k−1 internal distances no predecessor can be missing and X is a single arithmetic progression.

Suppose first that X has k internal distances. The global palette then consists entirely of those distances. In the one-run case it would have k−1 internal distances, so there are two runs, of sizes a,b with a+b=k. If they are in the same coset of hZ then all positive distances are multiples of h and a run of length at least ceil(k/2) supplies three consecutive sites of that step.

If the two runs lie in different hZ-cosets, their signed cross differences, with one fixed ordering of the runs, form one run of k−1 values of step h, all outside hZ. The longer run also supplies at least two positive distances in hZ. Consequently not all the signed cross differences can have different absolute values. There are opposite values, so the two cosets differ by h/2 modulo h and the convex hulls of the runs overlap. As their endpoints are in distinct cosets, some point of one run lies strictly between consecutive sites of the other: for nonsingleton overlapping intervals use an endpoint of one inside the other, and for a singleton use the singleton itself. That point is the midpoint. Thus all internal distances are in (h/2)Z and three sites are consecutive at step h/2.

In either case, write δ for the resulting step. The distances from the off-line p to three consecutive sites of spacing δ are also positive integer multiples of δ. By the strict reverse triangle inequality, distances to adjacent sites differ by less than δ, hence must coincide. Three distinct collinear sites cannot all be equidistant from p. This rules out k internal distances.

## The single arithmetic progression

The remaining case is a full progression of k sites with spacing h and at most one additional distance besides h,2h,…,(k−1)h. At most two sites are at a nonintegral multiple of h from p, because they must be on the same circle around p. Every consecutive pair of sites at integer multiples of h from p is equidistant from p, by the same strict inequality. There is at most one such consecutive pair: its midpoint is the perpendicular projection of p.

Removing at most two exceptional sites destroys at most four of the k−1 adjacency edges. For k≥7 at least two consecutive pairs remain, a contradiction. For k=6 equality must hold: two nonadjacent interior exceptional sites destroy four edges. Their indices have odd sum because their common midpoint also bisects the sole remaining consecutive pair. Among nonadjacent interior indices in {0,1,2,3,4,5}, this leaves exactly {1,4}. The projection of p is at index 5/2, and its distances to sites 0 and 2 are integer multiples of h. Their squared distances differ by ((5/2)²−(1/2)²)h²=6h², impossible since a difference of integer squares cannot be 2 modulo 4. This finishes the distinct-distance bound.

## Counting rare distances

For n sites with at most one rare distance and d positive distances, the number of unordered pairs is at least 1+(d−1)(n+1). Thus d≤floor(n/2). For n≥12, k≥floor(n/2) gives k≥6 and contradicts the bound just proved whenever an off-line point exists. On a single line every length is rare since its graph consists of paths. If A is covered by two lines then one of them contains at least ceil(n/2) sites; already for n=11 this gives six, enough for the same argument. The n=5 through 10 cases are covered by the stock five-through-ten certificate.

In particular this **completely resolves the two-perpendicular-lines alternative** left by diameter-squared-distance-field.md, even without the special radical or ray hypotheses. In the commensurable-squared-radius torsion family, a one-rare counterexample must now lie on the 24 rays in the single Q(√3) coordinate class described there. The result above is an ordinary geometric proof; a kernel receipt for the whole off-line implication remains separate.
