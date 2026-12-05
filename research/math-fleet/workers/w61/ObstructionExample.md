# A triangle-free graph on the first mixed three-term carrier

Put γ = ω + 2 and α = ω^(ω^γ). There is a triangle-free graph G on the well-order α with a final segment W of type α satisfying all of the following.

1. For every vertex in the entire graph, its neighborhood is bounded in α.
2. For each v in W, every sufficiently late endpoint y in W has infinitely many common neighbors with v in G.
3. In every infinite convex interval J of W, the induced graph on J contains finite subgraphs with arbitrarily large fractional chromatic number. This remains true after deleting any finite set F of ambient vertices together with the entire open neighborhoods of its members.
4. W contains an independent subset of type α.

The example proves that the first three conditions are jointly consistent at this ordinal. It also shows that large fractional chromatic numbers on every infinite interval can disappear on a full suborder. A countergraph would have to pass the fractional chromatic tests on every full suborder of the reservoir.

## Finite components

Choose finite triangle-free graphs Fₙ with fractional chromatic number at least n. For completeness, take N large and choose each edge independently with probability p = N^(-3/4). The expected triangle count is at most N^(3/4)/6. For s = ⌈4 N^(3/4) log N⌉, the expected number of independent s-sets is at most N^s exp(−p s(s−1)/2), which tends to zero. With positive probability there are fewer than N/2 triangles and no independent s-set. Removing one vertex from each triangle removes fewer than N/2 vertices and leaves a triangle-free induced graph H with independence number below s. A fractional coloring of H must have total weight at least |V(H)|/s, by summing the covering inequalities over its vertices. This bound tends to infinity.

## Vertices and edges

Use an initial segment M of type ω followed by α successive rows of endpoints, each of order type ω. This order has type α. Indeed ω·α = α since 1 + ω^γ = ω^γ, and ω + α = α. The endpoints constitute W. In each row, reserve the even positions. On the odd positions place the disjoint union of one Fₙ for each n ≥ 1, with each finite component occupying a consecutive block of odd positions in increasing order of n. The only edges between endpoints are the edges internal to these components. In particular every endpoint has only finitely many neighbors in W.

The collection of unordered nonadjacent pairs of distinct endpoints is countably infinite. Partition M into disjoint infinite sets indexed by those pairs. Join each member of the set indexed by {v,y} to precisely v and y. There are no edges within M. A triangle among endpoints would lie in one Fₙ. A triangle using a mediator would require an edge between its nonadjacent endpoints. Thus G is triangle-free.

## Verification

For each endpoint v, all neighbors lie in M or in the finite component of v. For a mediator the entire neighborhood has two elements. This proves boundedness for each individual neighborhood in the ambient ordinal. Each nonadjacent pair of distinct endpoints has infinitely many private common neighbors in M. For fixed v the exceptional endpoints, namely v itself and its endpoint neighbors, form a finite set. Choosing a cutoff above this set proves the tail assertion.

Every nonempty convex interval J of W has a least endpoint x. If J is infinite it contains x and its next n successors for every finite n, hence contains the whole tail of the ω-row beginning at x. This tail contains intact copies of Fₙ for all sufficiently large n. For a finite set F of ambient vertices the set (F ∪ ⋃{N(f) : f ∈ F}) ∩ W is finite: each forbidden endpoint has finitely many endpoint neighbors, and each forbidden mediator has two. Deleting this set spoils only finitely many of the chosen components. The deletion may remove infinitely many mediators. For surviving endpoints v,y outside F, no mediator private to {v,y} belongs to the open neighborhood of a member of F, because its only two neighbors are v and y. At most finitely many of those private mediators belong to F itself. Thus the same infinite-codegree tail assertion holds on the surviving endpoints even when common neighbors must survive the deletion.

The even positions form an independent set in the induced graph on W. They have type ω in each of α many rows, yielding type ω·α = α. They remain independent in G since adjacency of two endpoints is defined solely by their component edges.

## What happens under further thinning

The common neighbors supplied here all lie in M, so they disappear if W itself becomes the ambient reservoir and mediators are required to lie inside it. The even positions also carry none of the large finite fractional chromatic witnesses. For omega powers, the hereditary condition that finite fractional chromatic numbers are unbounded on every full suborder is equivalent to the absence of a full independent set, by the ordinal probability lemma together with compactness for finite marginal constraints. A proof for ω+2 must therefore exploit arbitrary full suborders or extra information on where witnesses lie; bounds on intervals and finite deletions alone cannot discharge that requirement.

## Fractional cost of a shared witness pool

Let G be any triangle-free graph, F a finite nonempty set of centers, y an endpoint and k ≥ 1 an integer. Suppose a finite set M of neighbors of y provides at least k distinct neighbors of each v in F. For each m in M, put Iₘ = F ∩ N(m). This is an independent subset of G[F], since two adjacent members together with m would form a triangle. Give this independent set weight 1/k for each occurrence in the list indexed by M, adding weights when several indices give the same independent set. Each v in F receives total weight at least k/k = 1. The total weight is |M|/k, so χ_f(G[F]) ≤ |M|/k. Equivalently, any finite pool covering all of F with multiplicity k must have at least k·χ_f(G[F]) elements.

On the full set supplied by the eventual-codegree theorem, take y above the maximum of the cutoffs for the finitely many members of F. Taking k common neighbors per vertex gives at least one finite pool M. Every covering pool, including one whose intermediates serve many centers, satisfies the same inequality. In particular if χ_f(G[F]) > K then |M| > kK. The order of the cutoffs supplies no finite upper bound on the size of M.

In the graph constructed above, even allowing mediators anywhere in the ambient order, there is no full suborder on which one uniform bound K on |M|/k holds for all finite center sets and all sufficiently late endpoints. Any full suborder contains endpoints from infinitely many distinct finite components, counting isolated endpoints as singleton components. Choose r endpoints from distinct components. For every endpoint y beyond those components, no endpoint can be a common neighbor of y and any of the r centers. The remaining common neighbors are precisely the private mediators for the r different pairs with y. These sets are disjoint. Every pool that supplies k witnesses per center must therefore contain at least kr elements. This applies for arbitrary r, including in the independent full suborder of even positions.
