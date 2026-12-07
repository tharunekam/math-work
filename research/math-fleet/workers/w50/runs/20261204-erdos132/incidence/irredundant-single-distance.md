# An irredundant squared distance has at most two occurrences on 25 or more sites

Let A be a finite set of distinct points in the real Euclidean plane, let d>0 be one of its squared distances, and let F be the subfield of the reals generated over the rationals by all other squared distances of A. If |A|≥25 and d∉F, then d occurs on at most two unordered pairs. In particular every squared distance occurring on three or more pairs belongs to the field of the other squared distances. The constant two in the multiplicity conclusion is attained for arbitrarily large A.

The argument below is independent of the relative degree-two theorem for six-site palettes. It uses an embedding into an algebraic closure to bound ranks; its final two-anchor step is real algebra.

## Five neighbours force rational recovery

Form the simple graph G whose edges have squared distance d. Around any vertex its neighbours lie on one circle of radius √d. After normalization to the complex unit circle, two neighbours are adjacent in G exactly when their ratio u has absolute value one and |1−u|=1. Then u+u⁻¹=1, so u²−u+1=0 and u³=−1. Consequently the cubes of their normalized directions are negatives of each other. Choose a real linear functional on ℂ that is nonzero on the finite set of these cubes. Its sign partitions the neighbours into two independent sets. Among five neighbours there are three in one part.

The three neighbours are noncollinear because they are distinct points of the same circle. Their pairwise squared distances a,b,c are in F. Their squared circumradius is
`abc/(2ab+2bc+2ca−a²−b²−c²)`.
The denominator is sixteen times the positive squared triangle area. This radius is exactly d, a contradiction. Thus G has maximum degree at most four.

## Distance-matrix rank gives two isolated vertices

Write K=F(d), and choose an embedding of K into an algebraic closure of the reals that fixes F and moves d. For algebraic d this follows from separability in characteristic zero. For transcendental d one can use substitution d↦d+1 directly in K. Compare matrices over a common extension. The original squared-distance matrix D and its image differ by a nonzero scalar multiple of the adjacency matrix of G.

Fix an anchor o. The doubled Gram matrix B has entries Bᵢⱼ=Dᵢₒ+Dⱼₒ−Dᵢⱼ and has rank at most two by planar realizability. Its image under the field embedding also has rank at most two because the minors are preserved. Their difference is the marked adjacency matrix, up to a nonzero scalar and a sum of two rank-one matrices (the row and column anchor vectors). Thus rank(G)≤6 over this field. A basis of at most six adjacency rows covers the support of every other row: a column zero on the basis is zero everywhere. Since each basis row has at most four nonzero entries, at most 24 vertices are nonisolated.

For |A|≥25 choose an isolate o as the new anchor. Its squared distances to every site are fixed by the embedding, so the difference of the two doubled Gram matrices is already a nonzero multiple of the adjacency matrix. Hence the adjacency rank is at most four and the number of nonisolated vertices is at most 16. There are at least two distinct isolates.

## Two isolates force a star of at most two edges

Use two isolated vertices as the origin and the point (1,0) in an orthogonal coordinate frame; the common squared scale s, their actual squared distance, is nonzero and belongs to F. Every point has coordinates (αᵢ,βᵢ) with αᵢ∈F and βᵢ²∈F, by subtracting its two squared distances to the anchors. Write cᵢⱼ=s((αᵢ−αⱼ)²+βᵢ²+βⱼ²)∈F. The actual squared distance is cᵢⱼ−2sβᵢβⱼ. A pair is marked precisely when its height product does not belong to F. Points on the axis are therefore isolated.

All marked products have one common value ρ. Indeed u=βᵢβⱼ and v=βₖβₗ on two marked pairs satisfy u²,v²∈F and u−v=(cᵢⱼ−cₖₗ)/(2s)∈F. If u−v≠0 then u+v=(u²−v²)/(u−v)∈F and u∈F, a contradiction. This proves u=v, and ρ∉F.

A direct way to see that only two nonzero heights occur is to fix a marked product uv. If w≠0 had both uw and vw in F, then uv=(uw)(vw)/w² would belong to F. Thus at least one product equals ρ=uv, forcing w=v or w=u.

On the nonzero heights use the equivalence relation βᵢ/βⱼ∈F. Since βⱼ²∈F×, this is equivalent to βᵢβⱼ∈F. Distinct classes are joined by all possible marked edges, and every such product is ρ. There cannot be three classes: fixing a site in one class forces the heights in the other two classes to be equal. The existence of d forces exactly two classes of nonzero heights. Holding one site fixed in either class shows that every site of the opposite class has exactly the same height. The classes lie on two horizontal lines.

If two distinct sites in one class have abscissas a,b, every site in the opposite class is equidistant from them and hence has abscissa (a+b)/2. It also has the common height of its class, so it is the only site in that class. The other class has at most two sites because a circle centred at the singleton meets its horizontal line in at most two points. Thus at most two unordered pairs realize d. The same last conclusion holds whenever two isolated vertices are already available, at any cardinality.

## Sharpness and relation to Erdős 132

Take (0,√2), (1,√3), (−1,√3), and any finite set of distinct points (r,0) with rational r. Both edges from (0,√2) to the two points of height √3 have squared distance 6−2√6, which is irrational. The two upper points have squared distance 4 from each other, and all squared distances to or within the rational axis are rational. This yields exactly two occurrences at every cardinality from three upwards.

This result constrains algebraically irredundant squared distances. It does not prove that every configuration has an irredundant squared distance, nor that all frequent labels together are generated by the rare labels. The algebraic closure rank argument, the neighbour colouring and the two-isolate recovery are mathematical proofs. The associated Lean modules are being verified in stages.
