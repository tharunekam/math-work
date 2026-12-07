# Dilation rigidity of gap-saturated B_h sets

Let h≥3 and let A be one of the infinite sets in *SaturatedPrimitiveGapPartition.md* with infinitely many vertex-disjoint proper witnesses for each non-gap. For an integer k≥1, every B_h extension of kA has at most k−1 extra sites, at most one in each nonzero class modulo k. More generally delete any m sites E⊂A before dilating. In any B_h set B containing k(A∖E), the zero class is contained in kA, and each nonzero class contains at most
```
2(8m)^(h/(h−1))+1           when m≥1,
1                            when m=0.
```
Thus the extra-site bound per class is O(m^(3/2)) for the original order three. It is uniform in k, in the locations of the deleted sites, and in the chosen extension.

Divide the zero class by k and use uniqueness of the maximal extension of A∖E from the earlier proof. In a fixed nonzero class let T be the set of integer quotients after subtracting the residue. Affine normalization preserves B_h, hence in particular positive differences between distinct sites of T are unique. For a difference d=t−u>0 of T, if d was a non-gap of A then an intact proper witness survives after deletion and forbids kd in B. If d is a surviving site gap of A∖E then B already realizes kd in its zero class, contradicting uniqueness of positive differences. Therefore d is the gap of a former site pair whose lower or upper endpoint is in E. This already gives the exact bound one for m=0.

For each such d choose one removed endpoint e and its role, giving at most r=2m colors. In the lower-endpoint color the other original site is e+d∈A, and in the upper-endpoint color it is e−d∈A. Take any 2n sites of T, partitioned into their lower n and upper n. Color each edge of the complete bipartite graph by the choice for its positive difference. Within each color all labels e±d∈A are distinct, since all ordered positive differences in T are distinct. There is no cycle of length 2j, j≤h, in that color: alternating edge differences have equal sums by cancellation of the vertices around the cycle, and the fixed sign and offset e preserve that equality. This is an equality of two disjoint multisets of j different A-sites, forbidden by B_h and padding.

Some color has at least n²/r edges. A graph with e₀ edges on at most 2n vertices has a nonempty subgraph of minimum degree at least e₀/(2n), by deleting vertices below that threshold until none remain (deleting all vertices would remove fewer than e₀ edges). If n≥4r the resulting minimum degree δ is at least n/(2r)≥2. All nonbacktracking h-edge paths from any fixed vertex end at different vertices: a repeated vertex or two paths to the same endpoint would produce a cycle of length at most 2h. The endpoints lie in a single part of size at most n, hence
```
n ≥ δ(δ−1)^(h−1) ≥ (n/(4r))^h.
```
This yields n≤(4r)^(h/(h−1)), a bound that also covers n<4r. Taking n to be the integer part of half the size of an arbitrary finite subset proves the claim even when the proposed extension starts out infinite.

In particular the positive-critical limsup, exact cross-pair progression rows can be constructed with uniform finite extension bounds after every integer dilation and every finite deletion. The proof gives an upper bound; no matching lower order in m is claimed.
