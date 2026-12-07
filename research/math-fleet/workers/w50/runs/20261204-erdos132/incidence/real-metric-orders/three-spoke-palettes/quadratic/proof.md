# Exact quadratic-palette frequency for actual Euclidean configurations

Let A be a finite set in the Euclidean plane. Suppose that twice every nonzero squared distance in A belongs to the list 2−√3, 1, 2, 2+√3, 6. Each of the two actual lengths √((2−√3)/2) and √((2+√3)/2) occurs on at most |A| unordered pairs. The same conclusion holds when the target edges lie within disjoint cells, the palette condition holds there, and all distances are scaled by one common positive factor.

## The physical certificate

Pick an oriented target edge o,b, with normalized squared distance d. For a noncollinear third anchor c, write e and m for the o,c and b,c normalized squares. The table uses K = ℤ[√3]. Its vertices are all triples (r,t,s) drawn from the palette augmented with 0. A site produces these three labels by measuring from o,b,c. Put U=r+d−t, V=r+e−s, g=d+e−m and Δ=4de−g². Define F(X,Y)=eX²−gXY+dY². Actual profiles satisfy F(U,V)=Δr. For any two profiles p,q, the normalized square between their sites satisfies ΔD=F(U_p−U_q,V_p−V_q). These equalities follow by expanding the real plane coordinates. The embedding of K into the reals is injective. Since Δ≠0, two sites with the same profile have zero distance and coincide.

If every site is collinear with o,b, set c=o, retain s=r, use Δ=4d, and use F(X,Y)=X². The same norm and difference tests follow from the one-dimensional component of the planar dot product. This branch includes sets of size two. When no target edge exists, its multiplicity is zero.

The candidate pool contains all profiles satisfying the norm test. Its adjacency test permits precisely the five normalized distances. The certificate searches both branches at each pool vertex, removing incompatible candidates after inclusion and counting target edges to already included vertices. The physical sites map injectively to one clique in this search. Every clique satisfies the target budget, including cliques omitting either original anchor. The canonical unordered multiplicity is the cardinality of the filtered ordered off-diagonal pairs divided by two.

## Reproduction and scope

Run `node replay.mjs` for a separate exact integer-pair calculation in K. Its 44 nonzero Gram frames (including both collinear frames) visit 12,744 compatible subsets with multiplicity across frames. The largest candidate pool has 16 profiles. Ten of the 44 full pools would fail the budget if one ignored incompatibilities. The proof uses neither a published classification of nine-site five-distance configurations nor a test based on numerical radicals.

The Lean sources are `QuadProfile`, `QuadCoverage`, `QuadFinite`, `QuadMetric`, `QuadAnchors`, `QuadFrequency` and `QuadPartition`. `QuadFrequency.lean` exports `Erdos132.QuadraticPalette.quadratic_extremes` for the canonical OMA pairMultiplicity. `QuadPartition.lean` exports `Erdos132.QuadraticPalette.partitioned` for independent cells at arbitrary common scale. The direct hosted Lean verdict is tracked per immutable source revision. The independent arithmetic replay does not by itself establish Lean acceptance.
