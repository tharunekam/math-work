# An ordinary 217-edge family cannot attain score 505 on fourteen colours

Let A=71. Larger A is impossible by the convex fork bound. Every thirteen-deletion retains at least 58 arcs, whereas a thirteen-colour template with 173 or 174 ordinary triples has at most 57. Consequently its ordinary triple count is at most 172 and each full ordinary degree is at least 45.

Write dᵢ=5+uᵢ, and let h count missing ordinary triples with no outward fork. There are twenty blank pairs. Distinct outward forks have distinct supports, so Σuᵢ=1 and Σuᵢ²=5−2h. This leaves h=0,1,2. The degree of a vertex v in the ordinary family equals

`36+4bᵥ−uᵥ(uᵥ+1)/2−Σ(i→v)uᵢ−hᵥ`,

where bᵥ is its number of blank neighbours and hᵥ counts incident nonfork holes. This identity counts the outward forks centred at v, then those centred at an incoming source and using v.

* For h=0 the whole blank graph has at most fourteen edges by the fork-cover pseudoforest theorem. There are twenty.
* For h=1 the deviations must be −1,1,1 and eleven zeros. Thus the ordinary degree is at most 37+4bᵥ and bᵥ≥2. Deleting any vertex of the one exceptional triple leaves a clean thirteen-set, which contains at most thirteen blank edges. All three vertices consequently have blank degree at least seven. The sum of blank degrees would be at least 3·7+11·2=43, exceeding 40.
* For h=2 exactly one deviation is one and the others vanish. The ordinary degree is at most 36+4bᵥ, so bᵥ≥3 at every vertex. The sum of blank degrees would be at least 42.

Hence A≤70 at E=217. Combined with the convex fork bound for E≤216, a score of 505 on fourteen colours requires at least 218 ordinary triples. The ordinary thirteen-colour premise and the fork-cover theorem are documented in the adjacent uniform-thirteen directory and blank-pseudoforest.md.
