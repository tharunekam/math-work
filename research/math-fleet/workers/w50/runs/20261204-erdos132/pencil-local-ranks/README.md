# Incidences among locally upper-ranked pinned distances

Let A be any finite set of distinct points in the Euclidean plane and W any finite set of distinct centres. For each w in W choose its own finite set P(w) of radii. Assume that from w to A there are fewer than K distinct distances strictly larger than each selected radius, where K≥1. The centre and target sets may overlap arbitrarily. In particular, choosing any subset of the K largest actual distances at each centre suffices. The inclusion of distance zero in the local spectrum covers the case w∈A.

Write h(x) for the number of w∈W with |x−w|∈P(w). For every X⊆A,
```
Σ_{x∈A} max(0,h(x)−1) ≤ (4K−2) Σ_{w∈W}|P(w)|,
Σ_{x∈X} h(x) ≤ |X|+(4K−2) Σ_{w∈W}|P(w)|.
```
More precisely, for any specified w, at most (4K−2)|P(w)| of its selected targets have a different selected centre no farther away than w. The remaining selected targets belong to the strict-nearest set at w. These strict-nearest sets are disjoint across different w in W. When several centres tie for nearest distance at x, every tied hit is contested; the excess estimate charges all but one hit at each x.

For an individual shell about w, choose any target y of radius r for which v≠w is another selected centre, at distance s≤r. On that shell every point farther than s from v belongs to one of at most K−1 longer distances *from v*. Each such length gives at most two circle intersections. The perpendicular projection onto v−w therefore supplies a half-plane with at most 2(K−1) excluded targets and a strictly positive supporting threshold at y, namely (r²+|v−w|²−s²)/2. The sharp circle sweep bounds the number of these y by 2(2(K−1)+1). The argument works even when the centres lie outside the target set. Summing over selected shells proves each contested-row bound. Summing the excess, retaining one nearest centre per target, proves the first displayed inequality. Adding one per target in X proves the second.

The exact-source implementation is split between `pencil-arcs/ChargedCircleShell.lean` (local spectrum, rank cut, local shell count) and `pencil-arcs/UpperCircleExcess.lean` (excess bound), followed by `LocalPinnedIncidence.lean` (strict-nearest partition and subset incidence bound). Earlier common-palette theorem statements are preserved by restriction. The source is a proof candidate pending the direct stock-compiler result. The numerical check in this directory uses exact integer squared distances and can be reproduced with `node regression.cjs`. It does not certify real geometry or Lean elaboration.
