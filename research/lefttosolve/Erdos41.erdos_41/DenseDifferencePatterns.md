# Dense patterns in the full difference set

Let A be any integer B₃ set and D=A−A. For any n-point test set X⊂ℤ form its simple graph with edge xy when x−y∈D and x≠y. Write e for its number of edges, M=n(n−1)/2−e, and w for the largest number of X-points in one translate t+A or one reflected translate t−A. For e>0,

    4e ≤ n(n+2w−4),       (n−w)(w−2) ≤ M.

Thus an edge density 2e/n²≥1/2+δ forces one translated or reflected overlap of size at least δn+2. For n≥8 and M≤n²/32 there is a single such copy missing at most

    [(n−2)−√((n−2)²−4M)]/2

of the test points. In particular one misses at most (1+o(1))M/n along n→∞ with M=o(n²). The asymptotic coefficient is attained by taking a large finite B₃ set as the main test block and adding one point with no edges to it. A sufficiently remote outsider has this property. Any different translate of the block intersects it in at most one point and any reflected translate intersects it in at most two, by uniqueness of nonzero differences and unordered pair sums.

If X is itself a Sidon set, 2e equals the cardinality of the intersection of its nonzero signed differences with D. Thus high overlap of the *global difference sets* forces actual pointwise agreement up to translation or reflection, and the result works with incomplete difference data. In the exact case X−X⊂D the whole X lies in one copy. If A−A=X−X and both sets have at least two points, equality forces X to be that entire copy of A, by uniqueness of each nonzero directed difference in A. This remains true for infinite X by the common-coordinate argument below.

## Common neighbors and proof

The triangle and finite clique facts for a B₃ difference graph were proved by Girão, Illingworth, Powierski, Savery, Scott, Tamitegama and Tan, *Induced subgraphs of induced subgraphs of large chromatic number*, §3.1, Claims 1–2 ([arXiv:2203.03612](https://arxiv.org/abs/2203.03612)). The following coordinate description also controls incomplete graphs.

If y−x=a−b is a nonzero edge, its ordered pair (a,b) in A is unique. The two full translates of D satisfy

    (x+D) ∩ (y+D) = (x−b+A) ∪ (x+a−A).

To see this, write z−x=u−v when z is not x. Legality of z−y forces two directed A-edges (u,v) and (a,b) to share their first or their second coordinate. Indeed if (u−v)−(a−b)=p−q, B₃ equates the multisets {u,b,q} and {v,a,p}. As u≠v and a≠b this forces u=a or v=b (equivalently, without a common coordinate the signed vector on the left cannot collapse to one directed difference). This proves one containment. Each listed copy lies in both translates by subtracting x and y. These copies contain both endpoints. Their only common points are x and y by pair-sum uniqueness.

For a clique, fix x and associate one nonzero directed A-edge to each other point. Any two edges agree in their first or second coordinate. If two heads differ then their tails agree and every third tail must equal the same value. Otherwise all heads agree. This proves the copy assertion even for arbitrary infinite index sets. The other local fact used below is that a point outside a fixed translated or reflected A-copy can be adjacent to at most two vertices on that copy. After translating and, if needed, reflecting, this is the two-slot fiber outside A for the map A×D→ℤ from [FullPairWindows.md](FullPairWindows.md).

Let d_x denote test graph degrees. For an edge xy its common neighbors other than x,y number at most 2(w−2) by the two-copy formula. Therefore d_x+d_y≤n+2(w−2). Summing over edges gives Σd_x²≤e(n+2w−4); Cauchy–Schwarz gives 4e²≤nΣd_x² and proves the first inequality. For a copy meeting X in w points, every one of the n−w outsiders misses at least w−2 edges to those points; all the counted missing edges are distinct. This proves the second inequality.

For the radical estimate, the first bound gives w≥n/2+1−2M/n. When M≤n²/32 and n≥8 this yields w−2≥5n/16. Put k=n−w. Then k≤16M/(5n)≤n/10≤(n−2)/2. Since k(n−2−k)≤M, solving the quadratic on its increasing branch gives the displayed bound. Its expansion for M=o(n²) gives the leading coefficient 1.

## Sharpness of the one-half threshold, including B₃ test sets

There is one infinite integer B₃ set A such that for every m≥2 its difference graph induces a complete balanced bipartite graph K_(m,m) on some 2m-point B₃ test set X_m. The edge density 2e/n² is exactly 1/2 and a translated or reflected copy can contain at most two of these test points, because each such copy is a clique. These realizations concern sparse test windows and do not assert a positive lower counting quotient.

Take disjoint m-element sets U,V of distinct powers of four, and let B be their largest element. Put T=10B and X=U∪(T+V). This X is B₃: equality of triple sums fixes the number of terms in the upper group since all low digits sum to at most 3B<T. The remaining three powers of four have unique unordered sum, which identifies each tested point. Its cross differences (T+v)−u are distinct and lie in [T−B,T+B] with maximum less than twice the minimum. Every within-group difference has absolute value ≤B.

Start with any finite B₃ prefix F of nonnegative integers. Choose q>10(max F+1), increasing it if needed beyond the diameters of all earlier test sets. Scale X by q and let Δ be the set of its positive cross differences. For each d_i∈Δ append to F the pair (M_i,M_i+d_i), where M_i=L 10^i, i=0,...,m²−1, and L>10(max Δ+max F+diam(qX)+1). In any equality of three-term sums the low parts lie in [0,L), so the decimal place counts identify how many endpoints came from each pair, and hence how many summands were old. The remaining equality has the form Σ c_i d_i plus an old-sum difference equal to zero, where Σ|c_i|≤3. Each new d_i is a multiple of q, and the old-sum difference has absolute value less than q. Therefore both parts vanish. No nontrivial signed relation of length at most three is possible among distinct positive d_i with max Δ<2min Δ: a two-term relation would equate distinct values, and a three-term relation would equate one positive term to two. Thus every upper-endpoint count agrees. The old summands agree by B₃ and padding to order three if needed.

All old nonzero differences are smaller than q, whereas nonzero test differences have size at least q. All differences between different fresh pairs or between an old and fresh point exceed the test diameter. Among differences from the same fresh pair, exactly the prescribed ±Δ occur. Thus on qX exactly the bipartite cross edges are present. The choice of q and L ensures that subsequent stages add no differences within any earlier test diameter. Iterating over m gives one infinite B₃ set with all the asserted induced patterns, and also preserves any prescribed finite starting prefix.

[DifferenceGraph.lean](DifferenceGraph.lean) verifies the shared-endpoint, common-neighbor containment, and clique coordinate lemmas on Lean 4.33.1. The density inequalities and the recursive construction here are mathematical deductions. [verify_difference_graph.py](verify_difference_graph.py) checks the inequalities on 84,315 finite induced graphs and 11 targeted near-complete cases, and verifies all four induced bipartite witnesses m=2,3,4,5 simultaneously in a 110-point B₃ prefix. The unrestricted lower-density question remains unresolved.
