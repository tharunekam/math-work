# Equality on all two-generator subcones of the original 24542 price regions

Let G be the subgraph of the sixteen-site Vega graph induced by physical mask 24542. Its twelve sites are 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12 and 14. For a nonzero, nonnegative capacity w, put S = ∑w. A half is a vector h with 0 ≤ h ≤ w and ∑h = S/2. Its edge mass is ∑ hᵢhⱼ over the 24 unordered edges of G.

**Theorem.** Choose any of the 94 original signed price regions. If w is a nonnegative combination of at most two extreme rays of this region, its minimum half-edge mass is at most S²/50. Equality holds exactly when the occupied physical graph is a complete blow-up of a five-cycle and all five independent classes have capacity S/5. Arbitrary real coefficients and the ray endpoints are included.

The [whole-region theorem](../zero-fibre/Equality-on-91-original-price-cones.md) already gives the result throughout 91 regions. For the remaining three regions the following counts include diagonal pairs. A strict pair has an explicit strictly sparse half for every combination with both coefficients positive. Each pair in the last column belongs to the [balanced-corner hull theorem](../Balanced-hull-equality-on-24542.md), which gives both directions of the equality criterion for its entire segment.

| Original index | Extreme rays | Unordered pairs with repetition | Strict pairs | Pairs of balanced rays |
|---|---:|---:|---:|---:|
| 7 | 1,765 | 1,558,495 | 1,558,429 | 66 |
| 85 | 1,618 | 1,309,771 | 1,309,735 | 36 |
| 87 | 2,426 | 2,943,951 | 2,943,896 | 55 |
| Total | 5,809 ray incidences | 5,812,217 | 5,812,060 | 157 |

For primitive rays v and w of masses S and T the certificate supplies integral doubled halves y and z. They satisfy 0 ≤ y ≤ 2v, ∑y = S and the corresponding conditions at w. At capacity av+bw the vector (ay+bz)/2 is a physical half. With A the symmetric adjacency matrix put

    d = 4S² − 25 yᵀAy,    e = 4T² − 25 zᵀAz,    g = 4ST − 25 yᵀAz.

The slack between the desired squared mass and fifty times the half's unordered edge mass, multiplied by four, is da²+2gab+eb². Both diagonal entries are nonnegative. For a,b>0 this expression is positive if g>0, if g=0 and d+e>0, or if g<0 and g²<de. All 5,812,060 strict pairs satisfy one of these three tests. A diagonal pair gives the one-ray assertion by taking equal positive coefficients. Two balanced rays lie in the convex hull of balanced capacities of the same price region, where the earlier equality theorem applies. This completes the proof.

Run `python3 replay.py` here in the worker checkout. Node reconstructs the forest and all extreme rays from the original signed inequalities. The C++ search writes two little-endian 16-bit endpoint codes for each pair, or a pair of reserved codes for two balanced endpoints. A separately written verifier reconstructs the physical adjacency from the vertex labels, checks all boxes and masses, evaluates the signed inequality by integer arithmetic and tests the five-cycle classes directly. The replay compares hashes of both the ray files and the regenerated witnesses. The method certifies all segments between original generators, including segments lying inside the region and pairs that do not span a face.
