# Almost-linear collision families with no dense ordinary B₃ subsequence

Let ω(n)>0 tend to infinity arbitrarily slowly. There is an infinite integer Sidon row A with all the following properties.

* Every off-site signed value u+v−w has at most two unordered proper representations (at most four ordered). Every ordinary triple-sum value also has at most two unordered representations.
* Each nontrivial equality has six distinct sites. Its support determines the unordered pair of triples up to interchange. Distinct supports meet in at most one site.
* On the first n sites of A every collision support hypergraph vertex has degree at most ω(n), so there are at most nω(n)/6 supports. One can require any fixed lower bound on the Berge girth. In fact the hypergraphs on sufficiently late tails have girth tending to infinity.
* There are arbitrarily late cubic-rich endpoints, with a positive absolute lower bound for |A∩[1,X]|/X^(1/3). On a single sequence of rank endpoints, every ordinary B₃ subset has relative rank density tending to zero.

This shows why the linear prefix edge count in a positive-density thinning theorem is substantially stronger than any prescribed unbounded multiplicative relaxation, even if the pair codegrees are bounded by one. Persistent lower cubic density on all scales remains a separate additional hypothesis.

## Finite high-girth obstructions

Consider again the six-uniform hypergraph of distinct solutions to the balanced three-term equality in [1,N]. From FourSignedNoDenseThinning.md, at n=N^α with α>1/5 the Bernoulli row of mean size n has, with probability tending to one, no independent subset larger than εn for any fixed ε>0. Fix g≥2 and choose
```
1/5 < α < g/(5g−1).
```
Delete a selected site from each of the following configurations. Every expected deletion count is o(n).

1. Nontrivial repeated-site comparisons of two triples have at most five distinct sites and one nonzero linear equation. Their count has mean O(n⁵/N). Also delete all nontrivial Sidon pair collisions, of expected count O(n⁴/N).
2. Two distinct signed equations on six-site supports intersecting in at least two sites, with equations identified up to overall sign, involve at most ten labelled sites. Two distinct equations of this form have linearly independent coefficient vectors; all coefficients on their supports are ±1. This includes different decompositions on the identical support. Hence their mean count is O(n¹⁰/N²).
3. For 3≤ℓ≤g, a loose ℓ-cycle of six-site supports shares exactly one vertex between neighbors with distinct join vertices, all other intersections empty. Its union consists of 5ℓ sites and every edge has four vertices private to it within the cycle. Its ℓ linear equations are independent by inspecting one private coordinate from each. Each cycle type therefore has mean O(n^(5ℓ)/N^ℓ). There are only finitely many types for each fixed ℓ. Since α<g/(5g−1)≤ℓ/(5ℓ−1), this is o(n).

Markov's inequality simultaneously bounds all deletion losses by o(n). All remaining collisions are six-distinct, the supports have one equation each, and the hypergraph is linear. If its incidence graph had a shortest Berge cycle of length at most g, its nonneighboring edges could not share another vertex: the resulting two-edge path in the incidence graph shortens that cycle. Neighboring edges cannot share an additional vertex by linearity. Thus it would be one of the deleted loose cycles. For length three, linearity and distinct join vertices suffice directly.

If three signed unordered proper records represented the same x, their negative sites would be distinct by Sidon. Cross-comparing the first and each of the others gives two distinct collision equations or two different decompositions on one support. No repeated-site comparisons survive, so the two six-supports both contain all three distinct sites of the first signed record and hence violate linearity unless the decompositions coincide. In the latter case the complementary record is already determined by the decomposition and the first record. Explicitly the negative site of the first record occurs in one triple; the two positive sites occur in the opposite triple. The other negative is the remaining site in that opposite triple. Likewise three ordinary triple representations generate two collision supports sharing the three sites of the first representation. A representation containing a repeated site cannot participate in any surviving nontrivial comparison. Both two-record bounds follow.

## Slowing down the degree growth

Use internal-coordinate tagged integer grafts and genuinely cubic-rich ordinary B₃ blocks as proved in FourSignedNoDenseThinning.md. Neither operation introduces a mixed nontrivial equality. For every j≥2, first construct a finite bad block T_j of relative independence at most 1/j and girth greater than max(g,j). Let K_j be its (finite) maximum collision degree. Choose a rank threshold t_j such that ω(n)≥K_j for all n≥t_j. Before planting T_j, append a cubic-rich B₃ block of sufficiently large prime order that the current prefix already has at least t_j sites. These new sites have degree zero.

Next append sufficiently many separately coded identical copies of T_j that they outnumber the preceding prefix by a factor of at least j. No pair of copies participates in a mixed nontrivial triple comparison. Every vertex of the current copies now has degree ≤K_j≤ω(n) whenever visible. Earlier vertices keep their previous degree bound, since the inequality ω(n)≥K_i was arranged for the whole tail after stage i. The finite initial prefix can begin empty or collision-free. The degree sum then gives the claimed bound for every prefix.

At the end of this group of copies, any B₃ subset contains at most the entire preceding prefix plus 1/j of the current sites, giving relative density at most 2/j. The intervening prime-field blocks give the separate positive upper cubic density assertion. Every fixed short-cycle length eventually disappears from all later components. The global conclusions follow because every nontrivial three-sum equality lies inside a single component.
