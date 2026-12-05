# Signed predecessor masks and translation rays in principal congruence quotients

In the infinite integral signed group Γ=SL₂(ℤ), write the four directions as S,S⁻¹,T,T⁻¹. The exact predecessor masks of the sphere of radius d≥3 are as below. A predecessor has length d−1 after right multiplication by the indicated letter. Unlisted masks have zero count.

| Mask | Count per indicated mask |
|---|---:|
| S alone or S⁻¹ alone | 2 |
| T alone or T⁻¹ alone | 2F_(d+1)−1 |
| S and S⁻¹ | 4F_(d−1)−4 |
| S,S⁻¹ and one specified translation | 2F_(d−2)+1 |

To prove this, start with twice the projective table in two-sided-radial-patterns.md, replacing s by both signed rotation directions. Only ±T^k have unequal signed lifts, at heights |k| and |k|+2. One negative pure lift per translation sign leaves the ideal count at height d and one enters from projective height d−2. The entering lift has both rotation predecessors at d−1, as well as its unique translation predecessor. This subtracts one per pure translation mask, adding one per mixed mask.

The signed squares adjacent to the exceptional directions account for all other changes. Projectively t^k s, k>0, has s as its sole predecessor. Indeed in ⟨s,r | s²=r³=1⟩ use t=sr. The reduced syllable word (sr)^k s has length 2k+1. A spelling with k+1 generators must have a rotation (translations alone are impossible). Hence it has exactly one rotation and k translations, with no syllable cancellations or mergers. Every r syllable is positive, so all translations must be t and the final s must be the single rotation. Negative k follows by symmetry. For k=±(d−1), the two signed lifts of each t^k s have one rotation predecessor and the other rotation neighbor above them. In total their four doubled rotation-only masks must be replaced by two single S and two single S⁻¹. All points neighboring a projective pure translation occur among the two cases already considered. The census program verifies these exact formulas on group elements through radius 17.

## Metric on integral translation cosets

In Γ and its projective quotient no vertex has both translation neighbors inward. For d≥3 this follows from the predecessor tables. At levels zero through two it follows by direct multiplication of the finitely many words. The integral Cayley graphs are bipartite, and the length on each doubly infinite T-coset tends to infinity at both ends (finite balls and infinite order). Thus along each translation coset the height function is exactly

    |x T^i| = a + |i−i₀|

for some integers a≥0 and i₀. A change from upward to downward steps would produce a vertex with two inward translation neighbors, so the unique change is from downward to upward. Every root-sphere point admits an infinite geodesic extension in one constant translation direction. These rays from distinct starting points of the same sphere stay disjoint: on different cosets they cannot meet, and on the same coset the two possible starting points head towards opposite ends.

## Single-translation matching in arbitrary principal quotients

With Δ_d=g∞(d)−g_n(d), for every n≥2, d≥0, k≥1 there is a matching into the original sphere at d+k from all but at most

    Δ_(d+k) − Δ_d

vertices of its sphere at d. Every paired point is xT^k or xT^(−k). The same bound holds projectively with the projective deficits. It controls deletions in an actual matching in this sparse two-neighbor relation.

Construct a section of the quotient spheres recursively in word length. For each finite point choose any inward translation neighbor if one exists, and otherwise an inward rotation neighbor; choose the corresponding lift by that edge from the already chosen lift of the parent. At each depth exactly Δ_d integral vertices are unchosen. Now choose one outward constant-translation ray from each integral sphere-d point. The resulting length-k transport is injective by the preceding coset geometry. For each single outward integral translation edge x→y, if y is chosen, then x must be chosen. Indeed if the image of x shortens then the image of y also shortens. Otherwise the image of x provides a finite inward translation neighbor, so the section chose some inward translation neighbor to build y. In the integral graph x is the unique such neighbor of y, forcing that parent to be x. This remains true if the two translation letters coincide in the quotient. Iterating, the Δ_d unchosen starting points have distinct unchosen endpoints. Among rays from chosen starting points at most Δ_(d+k)−Δ_d other endpoints can be unchosen. On all remaining pairs the projection is injective on both sides, as asserted. This also proves monotonicity of Δ_d directly.

In the power-saving range d+k≤c log n with c≤5.3374, the relative matching deficiency is O(n^(−η)φ^k) for a positive η depending on c; for k up to a sufficiently small constant times log n this remains power-small. This uses the actual congruence counting estimate and g∞(d) comparable to φ^d. At d close to the diameter the deterministic bound may exceed a whole sphere, and it makes no claim of an unrestricted matching there.
