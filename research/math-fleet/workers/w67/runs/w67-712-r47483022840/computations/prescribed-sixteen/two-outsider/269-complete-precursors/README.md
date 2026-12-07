# Complete marked 269-edge fifteen-vertex predecessors of codegree twelve

The distinguished pair has twelve neighbours and one outsider z. On deleting the pair, the old thirteen-vertex family has q edges. At extremality, the single-outsider cover bound is 269≤90+q+α. The unconditional marked caps on thirteen give q≤171 at independence at least seven and q≤168 at independence at least eight. At α≥9 use q+choose(α,2)≤136+66=202. Thus attaining 269 requires (q,α)=(173,6) or (174,5). For an equality case the set D of double spokes induces a matching in the old link of z. Its edges are exactly the pairs unused by both root links. This finite equality characterization was proved in the 17-vertex packet 6420b5955b777dcac182c93ce75de6c67f2d2014 in arbitrary ground order.

Input E173 uses 13,577 ordinary catalogue words (compressed UTF-8 lex words, blob b2d1adc82e4a171eed973c1451fce92f295535ef). E174 uses 138 plain words (f5e08c85697be5f82cf867a77c0e66c370926f6a). An exhaustive independent-set search constructs every α-set. A matching flag is obtained by adding one neighbour to each of distinct isolated α-set vertices; every flagged matching can be grown this way. Old hypergraph automorphisms split the flags into orbits. Every proper partial colouring is then enumerated by signed-component substitution and Boolean search, and the stabilizer action plus interchange of the two roots are quotiented as in the 17-vertex packet.

| Old edges | Eligible flags | Feasible flags | Ordered labelled assignments | Classes with an unordered root pair |
|---|---:|---:|---:|---:|
| 173 | 353 | 89 | 4406 | 863 |
| 174 | 1596 | 1121 | 85584 | 11275 |

All 12,138 representatives have 269 distinct edges, codegree exactly twelve, and pass all 1,365 physical tetrahedron checks per marked graph. The raw TSV files give old index, outsider z, duplicated-spoke mask D, matching cardinal, flag orbit size, flag stabilizer order and the old pair-colour string. D means double and X means empty. This is a finite predecessor census: it neither settles the sixteen-vertex 333 target nor the asymptotic original problem.

Run `node replay.js /path/to/math-work` against a Git object database with the two required catalogue blobs. This regenerates every TSV line, counts labelled assignments and tests each representative physically.
