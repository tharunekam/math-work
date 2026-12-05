# Relative-density prefix extension at order m raised to minus three halves

Let P,T be as in BohrPrefixTransplantation.md, with m=|P|≥1. There exists a subset S⊂T above 3 max(P) with P∪S a B₃ set and with relative density exactly
\[
                    \frac{1}{96m^{3/2}}
\]
inside T. Combining this with the earlier bound allows the larger of the available relative densities for each m (with the earlier supremum taken from below). In particular, at large m this improves the eventual cubic-budget loss from O(m⁶) to O(m^(9/2)).

Take w=1/(8m). As before, provisionally keep t∈T above 3 max(P) when ||θt−v||≤w/2 for a circle parameter pair (θ,v). Only enforce the m constraints ||v−θp||>5w/2, which preclude three-tail versus two-tail collisions. Their total failure probability is at most 5mw=5/8.

Call a positive difference d of two old elements dangerous if ||θd||≤2w, and call a two-term old sum e dangerous if ||2v−θe||≤2w. Give these two classes separate labels even when a difference and a sum have the same numerical value. The expected number of dangerous labels is at most 4wm²=m/2. By Markov the probability that their number exceeds 2m is at most 1/4. Thus some positive-measure set of good parameter pairs avoids all the first constraints and has at most 2m dangerous labels. Fix such a pair for which the provisional sequence T' has relative density w, possible by the pairwise-independence argument in BohrPrefixTransplantation.md.

Remove the finitely many vertices involved in the one-tail versus one-tail and one-tail versus two-tail collisions as in that note. For a dangerous difference d which is an ordinary difference in T, also remove its two unique endpoints; every realization as a pair-sum difference must use them by B₃. Each remaining bad representation corresponds either to a dangerous difference d and an uncancelled signed label a+b−c−e=d, or to a dangerous old sum h and a label a+b+c−e=h. In the latter case e differs from each positive vertex, since all tail entries exceed 3 max(P). For each fixed label, a specified vertex is contained in at most one positive-side representation and at most one negative-side representation. This follows by fixing that vertex and applying uncancelled signed-triple uniqueness or (for a negative vertex of the second type) ordinary triple-sum uniqueness. Thus at most 4m residual forbidden vertex sets are incident to each vertex. They have between two and four distinct vertices.

The two-vertex forbidden sets admit an absolute degree bound after finitely many further deletions. In the first type a two-vertex set forces 2a−2c=d, giving at most one pair per d by Sidon. Remove the finitely many such vertices. In the second type it forces 3a−e=h. If the same a belonged in the positive role to two distinct such edges, their two negative vertices would differ by h−h' for two distinct members of the finite old-sum list. Sidon gives at most one pair of vertices for each such nonzero difference, so only finitely many such a occur. If the same e occurred in the negative role of two edges, their two positive vertices would differ by (h−h')/3, giving the same finiteness. Delete these exceptional vertices. Every remaining vertex is incident to at most two two-vertex edges, one in each role.

Independently sample the remaining provisional vertices with probability p=1/(6√m). Delete each sampled vertex in a fully sampled forbidden edge. Conditional on a specified vertex being sampled, the probability it is deleted is at most
\[
                 2p+4mp^2\le 1/3+1/9<1/2 .
\]
Indeed an incident two-vertex edge needs one additional sample, and each larger edge needs at least two. Each provisional vertex therefore survives with probability at least p/2. If its exact survival probability is q_t, independently thin its survival with probability p/(2q_t), giving every marginal final probability p/2. This second thinning preserves avoidance of all forbidden edges.

Whether a fixed vertex survives is determined by its own sample, its second thinning coin, and the samples within the union of its incident edges. In the graph joining any two vertices in a common forbidden edge, maximum degree is at most 12m. Final survival events at graph distance greater than two are independent. Hence the variance of the count retained among the first n provisional vertices is O_m(n), by summing covariances only over boundedly many potentially dependent pairs per vertex. Chebyshev and Borel–Cantelli at square indices, then monotonicity, give final relative density p/2 in the provisional sequence. Its density in the original T equals wp/2=1/(96m^(3/2)). All collision types have been excluded, proving the claim.

The argument also permits any smaller positive limiting relative density by a further independent thinning. It is an infinite-subsequence theorem and does not require a lower density hypothesis on T itself.
