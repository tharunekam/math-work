# Unordered fitting errors on cycles over every field

Let C_n be the unit-weight cycle, n ≥ 3. In a matrix over a field K, the diagonal is arbitrary. An unordered off-diagonal pair is erroneous if at least one orientation differs from the 0 or 1 prescribed by adjacency. The two oriented entries may differ. Write D(n,r) for the fewest erroneous pairs among matrices of rank at most r, for 0 ≤ r ≤ n.

**The bounds.** Exact fitting has minimum rank n−2, so D(n,r)=0 for r ≥ n−2. Put d=n−r ≥ 3. Then

    d−1 ≤ D(n,r) ≤ d.

If d−1 > floor(n/2), then D(n,r)=d. Every witness achieving d−1 has errors forming a matching. For every n ≥ 4, D(n,n−3)=2. For every n ≥ 6, D(n,n−4)=3. Together these statements determine the full rank/error profiles through n=7.

| n | D(n,r) for r=0,1,…,n−2 |
|---|---|
| 3 | 3,0 |
| 4 | 4,2,0 |
| 5 | 5,4,2,0 |
| 6 | 6,5,3,2,0 |
| 7 | 7,6,5,3,2,0 |

**A path minor.** Order an m-vertex path as 0,…,m−1. With correct off-diagonal pairs, the minor with rows 0,…,m−2 and columns 1,…,m−1 is lower triangular with diagonal 1. An erroneous pair i<j can affect this diagonal or the upper triangle only in the row i, column j orientation. Its reverse is below the diagonal or outside the minor. Delete the pivot indexed by i (both its row i and paired column i+1). Doing so for every distinct smaller endpoint leaves a square triangular minor with diagonal 1. Thus path rank is at least m−1−s for s unordered errors. This argument permits arbitrary values on every diagonal and unrelated values in the two orientations.

Choose a cycle vertex incident with Δ errors, where Δ is the maximum degree of the graph of erroneous pairs. Deleting its row and column leaves a path on n−1 vertices with t−Δ errors. Hence every such matrix with t errors satisfies

    rank M ≥ n−2−t+Δ.

For t=0 delete any vertex. For t>0, Δ≥1, proving t≥d−1. Equality forces Δ=1, so the errors form a matching; its size is at most floor(n/2). This also proves that arbitrary errors all incident to one vertex cannot reduce rank below n−2.

**Universal upper bound.** Delete d distinct cycle edges to leave d disjoint paths, allowing singletons. On each path take minus its graph Laplacian. Its off-diagonal edge entries are 1 and its row sums vanish over every field. Its rank is at most its order minus one, and the shifted unit minor proves equality. Taking the block diagonal sum gives rank n−d and precisely d erroneous pairs, including d=n.

**Sharp integer constructions.** For a matrix M realizing a cycle with any error support, choose an uncorrupted cycle edge uv and let b=e_u+e_v. Insert one vertex on uv and take the enlarged matrix

    [ M − b bᵀ    b ]
    [     bᵀ    −1 ].

The old uv entries become zero, the two new edges have both entries 1, and existing errors are unchanged. Elimination on the invertible scalar −1 gives Schur complement M. The new rank is rank(M)+1 over every field, including characteristic two. A newly inserted edge is again clean and can be used at the next subdivision.

* Start at C₃ with the 3×3 all-ones matrix. Its rank is one and it fits exactly. Subdivision gives exact rank n−2 for every n≥3.
* Start at C₄ with the 4×4 all-ones matrix. The two diagonally opposite vertex pairs are erroneous and the rank is one. Subdivision gives two errors and rank n−3 for all n≥4.
* Start at C₆ with the adjacency matrix of K₃,₃ using the alternating cyclic bipartition. The three cross-part pairs missing from C₆ are pairwise disjoint. The two distinct row types have disjoint nonempty supports, so rank equals two over every field. Subdivision gives three errors and rank n−4 for all n≥6.

For n=3 a matrix of rank zero has three errors, also forced by the matching obstruction. For n=4,5 the same obstruction covers deficits where the K₃,₃ construction cannot fit. For n≥8 the inequalities leave some intermediate deficits undecided.

**Further location constraint.** Every nonempty proper vertex cover S of the erroneous pairs leaves fully fitted disjoint paths. If c is the number of surviving cyclic intervals, the block sum of their shifted minors gives rank at least n−|S|−c. This can strengthen the degree bound for a specified arrangement.

Classical graph minimum rank permits arbitrary nonzero edge weights and typically requires symmetry. Barrett, Bowcutt, Cutler, Gibelyou and Owens proved nullity invariance for subdivision adjacent to a vertex of degree one or two in that setting. The integer construction here preserves the prescribed unit weights and the unordered error support. [Minimum rank of edge subdivisions of graphs, ELA 18 (2009), 530–563](https://journals.uwyo.edu/index.php/ela/article/download/661/661/661).

The arguments above are mathematical proofs. The included JavaScript independently checks finite instances. The dedicated Lean task for the earlier five-cycle theorem is recorded in five-cycle.md. The statements here concern the cycle fitting problem within the Erdős 77 research programme.
