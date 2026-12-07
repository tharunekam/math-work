# Excluding 334 triples with a pair of codegree 12

The 16-vertex marked maximum satisfies **332 ≤ P(16,12) ≤ 333**. A 332-edge witness is in the parent directory. This upper bound is an exhaustive finite result conditional on the frozen complete ordinary catalogues and the previously checked 13–15 vertex marked bounds. It does not determine a limiting density.

The 334-edge search in README.md forces q∈{218,219,220}, where q is the number of old triples after deleting both roots. E220-receipt.json excludes all 286 types on 220 edges and E219-receipt.json excludes all 34,458 types on 219 edges. There is no marked 335-edge graph in the previously checked ordinary maximum roster.

## The 218-edge case

Every vertex of W has full degree 62 and the two outsiders u,v both have degree 65, because the sum of their degree excesses is zero. Deleting either outsider therefore gives 269 edges with marked codegree 12, attaining the 15-vertex bound. Delete u and call the old 13-vertex family F₀, with v as outsider, m=|F₀| and link independence α. The checked single-outsider inequality gives 269≤90+m+α. The 13-vertex bounds imply m+α≤179. For α≤5 use m≤174. At α=6 the E174 census gives m≤173. At α=7 use the registered bound 171, at α=8 or 9 use 168, and for α≥10 use m≤136+66−choose(α,2). Thus equality is possible only at (m,α)=(174,5) or (173,6), and the same holds after swapping u and v.

Let H be the unused pairs inside W, h=|H|, and let Y consist of vertices of W with both v-spokes present. Equality means every member of W outside Y has exactly one v-spoke. Every edge of the old link of v inside Y belongs to H, since using either root on the same W pair would give a tetrahedron. The independence bound costs exactly h vertices from Y, so that |Y|=α+h. If any hole is outside that induced link, or if two edges of that link meet, one can discard at most h−1 vertices from Y to obtain an independent set larger than α. Consequently the induced link is exactly H, a matching. Write T for the analogous set of double spokes at u. It contains both endpoints of all h matching edges and has size αᵤ+h. The two core degrees pᵤ,pᵥ lie in {44,45}. If C is the number of roots using uv, then h=92−pᵤ−pᵥ−C. Write f for the old codegree of uv; thus f=pᵥ−deg_F₀(v).

Deleting two W vertices gives an order-14 marked pair of codegree 10 with at most 219 edges. Their full pair degree is at most 9. Thus every W pair in F₀ has degree at most 8: a hole must become adjacent to u, while every non-hole acquires one root. Non-holes of degree 8 cannot also become adjacent to u. Likewise every W–outsider pair has full codegree at most 10 by the bound 217 at codegree 11 on 14 vertices. The pair uv has full codegree at most 10 by the 214 bound at codegree 12.

The matching and double-spoke data prescribe the entire degree sequence of the graph Lᵤ that must be attached to F₀. At v its degree must be f. At each i∈W it must be
```
48 + [i is a matching endpoint] − [i∈Y] − [i∈T] − deg_F₀(i).
```
Inside T precisely the matching pairs are mandatory and all other pairs are forbidden. On the edges incident with v the two 14-vertex pair bounds and the old triples iuv forbid further choices, also accounting for either root that uses uv.

The verifier tries every 174-edge type, marked v, C, second old degree and matching candidate. When neither deletion has 174 edges it tries every 173-edge type with both old degrees 45. There are 312 retained flags in the first enumeration and 126 in the second. All 438 contradict one of the required vertex degrees of the new link. The replay independently computes each contradiction with integer domains and with sets of mandatory and forbidden neighbours. Exact per-flag records are in E218-receipt.json. The matching constraints are necessary for any 334-edge solution, so a contradiction even before colouring suffices.

From the run directory, execute
```sh
node computations/prescribed-sixteen/two-outsider/verify218.cjs computations/prescribed-codegree-transfer/thirteen/E174.txt computations/prescribed-codegree-transfer/thirteen/E173.gz
```

Frozen 13-vertex input Git blobs are f5e08c85697be5f82cf867a77c0e66c370926f6a and b2d1adc82e4a171eed973c1451fce92f295535ef. The 13-vertex independent-set bounds are recorded under computations/prescribed-sixteen/single-centre-caps. The marked 14- and 15-vertex bounds are in computations/prescribed-fourteen-fifteen.
