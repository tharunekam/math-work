# Diameter matchings forced by few rare distances

Let P be n distinct points in the Euclidean plane. Let R be the number of positive realized distances that occur at most n times, counting unordered pairs. All thresholds below refer to the original n.

## Two frequent lengths require a large common vertex cover

Suppose T is a set of t sites, and all pairs at either of two distinct lengths d,e have at least one endpoint in T. The union of the two distance graphs has at most

    n + (2t)(2t−1)

edges. Indeed, put the two circles of radii d,e around each site in T. These 2t circles are distinct. Assign each pair to the incidence of its other endpoint with its chosen center's circle, choosing either endpoint in T if there are two. This is an injection into the point–circle incidences. At a point lying on k circles its k incidences cost at most 1 + binom(k,2). Summing the pairwise circle intersections costs at most 2 binom(2t,2), proving the claim.

Consequently, if both lengths occur more than n times then t>√n/2. In particular, at most one frequent length can have a maximal matching of size at most √n/8 in its own distance graph. The endpoints of two such maximal matchings would give a common cover of size at most √n/2.

## Successive diameters

Set h=R+2. If n≥4, some subset obtained by deleting at most √n/2 sites has a diameter matching of size greater than √n/(4h). No spread, collinearity, concyclicity, smoothness or connectivity assumptions enter.

In the current residual set choose a maximal matching of diameter pairs. If it exceeds √n/(4h) stop. Otherwise delete its endpoints. Each continued step strictly lowers the diameter because the endpoints of a maximal matching meet every diameter edge. If h steps continue, they remove a total of at most √n/2 sites. At least two sites remain at all stages since n≥4. The h distinct successive diameters include at least two frequent lengths in P. All pairs in P at each of these lengths have an endpoint among the removed sites: a pair either disappeared at an earlier step or belonged to the current diameter graph and was covered. This contradicts the preceding bound.

The standard crossing lemma for diameters also gives pairwise crossing interiors for the returned disjoint diameter segments. In particular both sides of any one such edge give two convex-hull chains containing the other endpoints in paired monotone order.

## Robustness of convex-layer localization

For any k≥1 suppose T contains t sites and Q=P∖T has at least k+1 distinct positive lengths. Let S be the number of sites in the first k+1 convex-vertex layers of Q, successively removing vertices of the convex hull, keeping collinear boundary nonvertices for later layers. If

    (2t)(2t−1) + 2(2k+1)S ≤ n+1,

then R≥k. Indeed, the largest k+1 distinct lengths of Q each occur at most (2k+1)S times within Q, by the large-distance graph and depth lemmas in the source below. If two of them were frequent in P, their edges within Q would total at most 2(2k+1)S. Their other edges have a common cover T and total at most n + (2t)(2t−1), by the first incidence argument applied just to those covered edges. The sum would be ≤2n+1, contradicting the two frequent lengths. Thus at least k of the chosen k+1 lengths are rare in P.

For a sequence n→∞ and t=o(√n), if the maximum convex-layer size in Q is o(n), this gives R→∞. Each fixed number k+1 of distinct lengths does exist eventually, since for any two fixed distinct centers in Q, pairs of their distance values specify at most two sites. Thus |Q|→∞ forces its number of distinct lengths to tend to infinity. Equivalently a bounded-R sequence retains a linear-size early convex layer after *any* o(√n) adversarial deletions. The size constant may depend on R. Taking t sufficiently small times √n has the same qualitative consequence.

Source for the intrinsic convex-layer inequality: [Independent investigation of Erdős problem 132, Sections 2–3](https://erdosproblems.ai/wiki/research/erdos_132/independent/large_distance_graph_and_convex_extension). The vertex-cover and robustness arguments above are conventional mathematical proofs, separate from the upstream Lean statement. A large diameter matching is a necessary condition for a bounded-R sequence and does not by itself rule one out.
