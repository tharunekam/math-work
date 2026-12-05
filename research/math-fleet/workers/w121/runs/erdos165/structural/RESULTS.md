# Two constraints on a Ramsey counterexample

The lower bound of Hefty, Horn, King and Pfender gives coefficient 1/2 for `R(3,k) log(k)/k²`. Shearer's upper bound gives coefficient 1. Robert Morris's 2026 ICM survey records this factor-two gap. Throughout, logarithms are natural. [HHKP, arXiv:2510.19718](https://arxiv.org/abs/2510.19718) · [Morris, ICM 2026](https://doi.org/10.1137/25M1833369)

## A triangle-free template must retain a positive fraction of the vertices

Suppose a graph H has N vertices and independence number smaller than k. Let B be a triangle-free graph on m vertices, and suppose there is a graph homomorphism H → B. Then

```text
N ≤ (k−1) χ_f(B).
```

Indeed, take a fractional coloring of B. The inverse image of every independent color class is independent in H, so that class covers at most k−1 vertices of H. The sum of the covering weights over H is at least N. On finite graphs the fractional coloring linear program attains its minimum.

If N = (c+o(1))k²/log k with c>0, then m/N ≥ c−o(1) whenever m≤N. This follows from the theorem of Martinsson and Steiner that χ_f(B) ≤ (√2+o(1))√(m/log m). To check the inversion, m tends to infinity and m/log m ≥ (c²/2−o(1))k²/(log k)². First this gives log m ≥ (2−o(1))log k. The assumption m≤N gives the reverse inequality with coefficient 2. Substitution then gives m ≥ (c²−o(1))k²/log k. [Martinsson and Steiner, Theorem 1.4](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/random-independent-sets-in-trianglefree-graphs/96C3DB05CF608F9FA06215F8135319A0)

In particular, an arbitrary random lift or uneven blow-up over a triangle-free template of order at most N/2 has coefficient at most 1/2 in the limit. Random deletion of edges between fibres preserves the projection homomorphism. A graph family beating the conjectured coefficient by a fixed δ>0 must have each triangle-free image on at least (1/2+δ−o(1))N vertices. The argument gives a necessary condition even if isolated or unused template vertices have been discarded. A construction that adds edges within fibres need not have a homomorphic projection.

There is an exact obstruction to using this implication as a general upper bound. Add edges to H while preserving triangle-freeness until it is maximal. This preserves the inequality α(H)<k. In a maximal triangle-free graph, the only vertices a homomorphism to another loopless triangle-free graph can identify are twins with equal open neighborhoods. For nonadjacent non-twins u,v, orient the pair so that x is adjacent to u and not v. Maximality gives a common neighbor y of x and v. The path u–x–y–v maps to a triangle if u and v have the same image. Adjacent vertices cannot have equal images because the target is loopless.

Conversely, quotienting by equality of open neighborhoods yields a triangle-free graph. Twins are mutually nonadjacent, and two distinct twin classes are either completely joined or have no edges between them. A triangle of classes would lift to a triangle of representatives. Thus the number of twin classes is exactly the minimum number of vertices in a triangle-free homomorphic image of a maximal triangle-free graph.

If such a graph has m twin classes, at least 2m−N vertices are in singleton classes. At coefficient c>1/2, this supplies at least (2c−1−o(1))N singleton vertices. As c approaches 1, the fraction of singleton vertices approaches 1. The eight-vertex Möbius ladder already exhibits the obstacle to an unconditional halving theorem. It is maximal triangle-free, has independence number three and eight distinct open neighborhoods. It attains the lower example for R(3,4)=9. The upper bound follows because a triangle-free graph on nine vertices with no independent four-set would have every degree at most three and every anti-neighborhood of size at most five by R(3,3)=6. It would therefore be 3-regular on nine vertices.

## Exchangeable conditioning cannot raise the expected local Shearer score

For integer d≥1 put f(0)=1 and f(d)=(1+d(d−1)f(d−1))/(d²+1). Shearer's degree-sequence theorem gives α(G) ≥ Φ(G) = ∑ f(d(v)) on triangle-free graphs. The following consequence concerns uniform induced samples, including sampling with a fixed size and Bernoulli sampling with a common retention probability. [Shearer, 1991](https://doi.org/10.1016/0095-8956(91)90080-4)

For any finite graph G and a vertex sample U invariant under permutations, E Φ(G[U]) ≤ Φ(G). It suffices that the sampling law, restricted to each closed neighborhood, be exchangeable. Fix v with degree d and condition on the size j of U∩N[v]. If j>0, the probability that v is retained is j/(d+1), and its induced degree when retained is j−1. Its conditional expected contribution is therefore h(j)/(d+1), where h(0)=0 and h(j)=j f(j−1) for j≥1.

The function h is nondecreasing. For d≥1 the exact increment is

```text
h(d+1)−h(d) = (d+1−2d f(d−1))/(d²+1).
```

At d=1 the increment is zero. For d≥2, induction in the recurrence gives f(d−1)≤1/2, so the increment is positive. Every retained size satisfies j≤d+1, and summing the vertexwise inequalities proves the result. At each successive round the sampling parameter or retained size can depend on the whole past. If the conditional rule is exchangeable on the current graph, the scores form a bounded supermartingale. Optional stopping at an almost surely finite time preserves the same expected upper bound by dominated convergence.

This leaves room for selecting a favorable sample, weighting vertices nonuniformly, or keeping dependence information beyond degrees. For example the three leaves of the star K₁,₃ have score 3, while the whole star has score 46/25. The proof rules out a gain from averaging homogeneous thinning alone.

## Verification and scope

`Structural.lean` checks the homomorphism fibre lemma for adjacency relations, the monotonicity of h, and the upper bound after averaging h against a finite probability mass function. The closed-neighborhood conditioning identity and the asymptotic corollaries above are written mathematical arguments. The source does not discharge the registered Ramsey asymptotic.

`python audit.py` independently enumerates all labelled graphs through order five and all labelled triangle-free graphs of order six. It checks all 404,363 induced subsets and all 47,028 fixed-size expectations in exact rational arithmetic. On 251 maximal triangle-free graphs it tests all 44,361 partitions against the twin criterion. It also checks 752 weighted blow-ups and sparsified lifts, and the eight-vertex Möbius ladder. The results are recorded in `audit.json`.
