# Sharp sumset expansion by every bounded-doubling window

Let A be an arbitrary n-element integer B₃ set and B any finite set of m integers, with |B+B|≤Km. For fixed K and m→∞, define
```
Wₙ(B)=max Σ_{d∈D} |B∩(B−d)|
```
over sum-free D⊂(B−B)∩ℕ₊ satisfying 2|D|≤n. The sum-free restriction includes repeated summands. Then, uniformly in B,n,
```
nm−Wₙ(B)−o_K(m²) ≤ inf_{|A|=n, A ordinary B₃} |A+B| ≤ nm−Wₙ(B).
```
The upper inequality has an exact integer construction for every finite B and n, without a doubling restriction. When B lies in an arithmetic progression with stride M and quotient diameter H, the constructed row can be taken of diameter O((H+n)³+M(H+n)), by *ShortProgressionGapUniversality.md*. In particular it is cubic when H=O(n) and M=O(n²). In the same progression setting the error may also be bounded by o(H)m as H→∞, without a relation among H,m,n.

For the lower bound use S=B−B. Plünnecke–Ruzsa gives |S|≤K²m, |S+S|≤K⁴m, while |S|≥m. By *SmallDoublingGapMatchings.md* all but o_K(m) actual edges of A with differences in S form a single matching. All its positive differences are distinct and sum-free, since a Schur triple would produce a three-cycle of these disjoint edges. Call them D. The total pair intersections between translates a+B from these pairs is exactly Σ_{d∈D}|B∩(B−d)|. Each exceptional pair costs at most m, and the first two terms of inclusion and exclusion give the asserted lower bound. Working directly in the progression with its local matching theorem gives the o(H)m variant. Equivalently one may apply the matching theorem to all bounded-length multiples of M when considering MB₀ rather than B₀.

For the upper bound take any maximizing D, and use the exact prescription in *ShortProgressionGapUniversality.md*, with stride 1, H=diam B. The only differences of A in [1,H] are precisely D and form a matching. Thus there are no triple intersections of the translates a+B, and the second-order inclusion and exclusion is exact. For B contained in a progression, divide its differences by M to make the prescription and use the stated stride. Singletons have Wₙ=0 and |A+B|=n with no argument needed.

## A sharp uniform bound depending only on n and m

Every feasible D defines an undirected graph on B, joining two elements if the absolute difference belongs to D. This graph has precisely the objective number of edges. It is triangle-free, since its three positive differences would add. It is k-degenerate for k=|D|: the smallest member of each nonempty induced subgraph has at most one larger neighbor for each of the k positive directions. If 2k≤m, delete vertices of degree at most k until 2k remain and apply Mantel's bound k² there. The total is at most k(m−2k)+k²=k(m−k). For 2k≥m Mantel alone gives at most ⌊m²/4⌋. As k(m−k) increases up to m/2, writing k₀=min(⌊n/2⌋,⌊m/2⌋) proves Wₙ(B)≤k₀(m−k₀); for m odd and k>⌊m/2⌋, this is exactly Mantel's integral bound.

Consequently, if m/n→λ in (0,∞), the sharp lower limit over all such A,B is
```
|A+B|/(nm) ≥ 1−λ/4−o(1)             if 0<λ≤1,
|A+B|/(nm) ≥ 1/2+1/(4λ)−o(1)        if 1≤λ<∞.
```
These values are attained with B an arithmetic progression and cubic-diameter A (for instance stride 1), so the sharpness applies to any allowed class containing arbitrarily long intervals, such as K≥2. For K<2 nontrivial growing integer windows do not exist because |B+B|≥2m−1. At equal cardinalities the sharp lower fraction is 3/4.

The arithmetic-progression conclusion has a stronger exact lower bound at every m,n, proved separately in *ShortProgressionGapUniversality.md*. The variational formula here allows arbitrary window geometry and supplies a common set of permitted gap labels for simultaneous weighted objectives, subject to using an ambient difference palette of bounded doubling.

## Dependence on torsion in the ambient group

The torsion-free conclusion holds without change for any torsion-free abelian group: the elements involved generate a finitely generated torsion-free subgroup, which has a translation-invariant total order. For arbitrary abelian groups a different sharp universal value arises. A residual matching on A has k≤n/2 actual edges, each with a distinct nonzero difference up to sign. None has order two because the two opposite ordered pairs would have equal nonzero differences. The signed collection of all these gaps contains no zero-sum triple, including repeated labels. Draw an edge within B when its difference is any of these signed labels. This is a triangle-free graph, and its edge count equals the sum of translate intersections for the k residual pairs: for each signed pair of labels, using one chosen orientation counts every corresponding B-edge once. Hence the sum is at most both ⌊m²/4⌋ and km. The bounded-doubling matching proof itself applied to any abelian group. It follows that the sharp uniform lower limit for |A+B|/(nm), when m/n→λ, over *arbitrary abelian groups* is
```
max(1−λ/4, 1/2).
```
For sharpness take m divisible by four, G=ℤ×(ℤ/mℤ), and B the subgroup in the second coordinate. Use k=min(⌊n/2⌋,m/4) distinct odd residues modulo m up to sign: exactly m/4 such classes exist. Choose n−k distinct integer tags that themselves form B₃, for example powers of four. Each of k tags contributes the two vertices (tag,0),(tag,d) for its own selected direction; each other tag contributes only (tag,0). Equality of triples recovers the tag multiset. Cancel common actual sites, and pair the remaining terms by equal tags. Their residual differences give at most three nonzero signed odd labels adding to zero modulo m. One cannot vanish; three sum to an odd residue; two would require the same tag with opposite signs, which contradicts cancellation. This verifies B₃, including repeated terms. The sumset consists of exactly n−k entire cosets, giving (n−k)m. The window has doubling one. Finite ambient groups also suffice by replacing the tag coordinate with a finite cyclic group larger than three times the largest tag. Thus the stronger behavior at λ>1 for integer windows requires torsion-free ordering.
