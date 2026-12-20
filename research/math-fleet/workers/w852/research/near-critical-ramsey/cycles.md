# Unordered fitting errors on cycles over every field

Let C_n be the unit-weight cycle, n ≥ 3. In a matrix over a field K, the diagonal is arbitrary. An unordered off-diagonal pair is erroneous if at least one orientation differs from the 0 or 1 prescribed by adjacency. The two oriented entries may differ. Write D(n,r) for the fewest erroneous pairs among matrices of rank at most r, for 0 ≤ r ≤ n.

**The exact profile.** Exact fitting has minimum rank n−2, so D(n,r)=0 for r ≥ n−2. Put d=n−r ≥ 3. Then

* D(n,n−3)=2 when n≥4.
* D(n,n−4)=3 when n≥6.
* In every other case with d≥3, D(n,n−d)=d.

The only error supports of size d−1 that attain nullity d are two crossing chords for d=3 or three pairwise crossing chords for d=4. For each chosen set of four or six cyclic endpoints respectively, exactly one such matching exists. Their counts are binom(n,4) and binom(n,6). The first five rows of the profile are as follows.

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

For n=3 a matrix of rank zero has three errors, also forced by the matching obstruction. For n=4,5 the same obstruction covers deficits where the K₃,₃ construction cannot fit. The uniform lower bound for every remaining deficit follows from the forcing argument below.

**Trusted forcing.** Seed a set of coordinates of a vector in the right kernel of M. A row at a known vertex determines a new coordinate if that vertex has precisely one possibly nonzero unknown neighbor and its coefficient there is a prescribed 1. Its diagonal term is known. Count a pair as possibly nonzero in both directions if it is an error or a cycle edge; only correct cycle edges serve as pivots. If s seeds determine all coordinates, restriction injects the kernel into K^s, so nullity is at most s.

**One additional erroneous pair costs at most one seed.** Fix a successful ordered forcing sequence. For a new error uv, seed whichever of u,v occurred later in the original discovery order (use any order within the original seeds). Replay the old sequence, skipping targets already known. When either endpoint acts as a row, its counterpart is known: the later endpoint was preseeded, and if the row is the later endpoint, the earlier one had already appeared by the original use of that row. A lost cycle pivot from u to v originally discovered its later endpoint, which has been preseeded. All other original pivots remain valid. Induction over the replay proves the claim for any directed entries on the new pair.

**Two defects not forming crossing chords admit two seeds.** If one defect is a cycle edge, seed its two endpoints, viewing the rest of the cycle as a path. If the other is also a path edge, propagate from each end up to it; the two fronts cover the whole path. If it is a chord, proceed from the ends to its first and last endpoint, then traverse the middle once both endpoints are known. This includes a chord sharing an endpoint with the first edge. If both defects are chords sharing a vertex, seed the common vertex and its next cyclic neighbor; walk forward from the neighbor without using the common vertex as a pivot row. If they are disjoint noncrossing chords, write the endpoints in cyclic order a,b,c,d with pairs ab and cd. Seed a and its neighbor toward b. Walk along that arc to b, then propagate outward from a toward d and from b toward c. Now both ends of cd are known, enabling traversal of the remaining arc. Thus whenever t≥2 errors contain a pair of these kinds, two seeds for that pair and one for each other error prove nullity at most t. The independent two-error argument and initial finite corroboration were recorded in [the original PR discussion](https://github.com/tharunekam/math-work/pull/494#issuecomment-7497441376).

**Mutually crossing chords admit four seeds.** Choose one chord a₁b₁. Every other chord has one endpoint in each open arc between a₁ and b₁. Two such chords cross exactly when their endpoint orders on the two arcs agree in the forward cyclic direction. The complete cyclic order is therefore a₁,…,aₜ,b₁,…,bₜ with pairs aᵢbᵢ and arbitrarily many unmarked vertices in each gap. Seed a₁,b₁ and their respective forward neighbors. Advance through both arcs until the two fronts reach a₂,b₂. With both endpoints of their chord and both predecessors known, the two rows determine their forward neighbors. Repeat up to aₜ,bₜ, then finish the two arcs ending at the original seeds. Vertices inside an arc only require their predecessor to be known. A front may wait for its mate, so the argument includes unequal arc lengths and consecutive endpoints.

For t≥4, either some two errors admit the preceding two-seed argument or all are mutually crossing chords and four seeds suffice. In either case nullity is at most t. Thus d≥5 requires at least d errors. If t=2 or 3 and nullity t+1 is achieved, every pair must cross. Conversely every prescribed pairwise-crossing mask with two or three chords comes from the indicated C₄ or C₆ witness by subdividing its clean cyclic arcs, in their cyclic order. The necessary endpoint counts are n≥4 and n≥6. This proves both the formula and the support classification.

**Further location constraint.** Every nonempty proper vertex cover S of the erroneous pairs leaves fully fitted disjoint paths. If c is the number of surviving cyclic intervals, the block sum of their shifted minors gives rank at least n−|S|−c. This can strengthen the degree bound for a specified arrangement.

Classical graph minimum rank permits arbitrary nonzero edge weights and typically requires symmetry. Barrett, Bowcutt, Cutler, Gibelyou and Owens proved nullity invariance for subdivision adjacent to a vertex of degree one or two in that setting. The integer construction here preserves the prescribed unit weights and the unordered error support. [Minimum rank of edge subdivisions of graphs, ELA 18 (2009), 530–563](https://journals.uwyo.edu/index.php/ela/article/download/661/661/661).

The arguments above are mathematical proofs. The included JavaScript independently checks finite instances. The dedicated Lean task for the earlier five-cycle theorem is recorded in five-cycle.md. The statements here concern the cycle fitting problem within the Erdős 77 research programme.

## Paths and their disjoint unions

For a linear forest on n vertices with p path components (including singletons), the exact minimum error count at rank at most r is max(0,n−p−r), over any field. Seed an endpoint of every path, then use its rows in path order. The one-extra-seed proof shows that t erroneous pairs, including pairs joining different components, give nullity at most p+t. For r<n−p delete n−p−r edges and take minus the Laplacian of every remaining path. Its shifted minor and its all-ones kernel vector give rank equal to its order minus one. For r≥n−p the unmodified forest fits exactly.

One can also preseed each distinct later endpoint of changed upper-triangular entries in the chosen discovery order, permitting all lower-triangular entries to vary freely. The Lean lower bound uses only the unseeded columns. For the upper bound, a Laplacian factors through one coordinate per surviving edge, giving rank at most the number of such edges, and each pair joined once has both prescribed unit entries over any field.

The edge-subdivision argument likewise applies to an arbitrary linear map A:V→W with b:K→W and c:V→K. The enlarged map sends (x,t) to (Ax+b(t−cx),cx−t). Its kernel consists of (x,cx) for x in ker A, so its rank rises by one in finite dimension. On a cycle take the column and row supported on the two edge endpoints.
