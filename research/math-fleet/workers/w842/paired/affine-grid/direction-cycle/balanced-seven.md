# Seven more forbidden palettes at order 48

For each m in {1064,1065,1066,1067,1068,1071,1072} and every c>m there is an exact c-edge-coloring of the countably infinite complete graph in which each infinite induced complete subgraph avoids m colors.

| Target | Tail shift | Excluded internal count | Forbidden support count on 48 anchors | Uniform construction starts at q | Finite witnesses |
| --- | --- | --- | --- | --- | --- |
| 1064 | 4 | 1060 | 34 | 82 | 1,230 |
| 1065 | 5 | 1060 | 34 | 82 | 1,230 |
| 1066 | 4 | 1062 | 33 | 92 | 1,414 |
| 1067 | 5 | 1062 | 33 | 92 | 1,414 |
| 1068 | 4 | 1064 | 32 | 97 | 1,666 |
| 1071 | 5 | 1066 | 31 | 107 | 1,942 |
| 1072 | 4 | 1068 | 30 | 122 | 2,364 |

The [balanced six-target proof](balanced-six.md) gives the four-role construction and its exact finite capacities. For each row use the indicated q₀ in the [alteration model](alteration-proof.md). Above it the independent-draw uniform inequality applies with conflicts counted only when two supports share a cross-edge. In the finite range the [balanced model](balanced-alteration.mjs) also tries three through twelve copies of each anchor. Both constructions make two private pairs of opposite cross-edges on each retained support. Every induced internal palette has size T(s)−2F, where F counts its full supports.

For each row x=m−h is above T(46), has opposite parity to T(47), and is below T(48)−2(r−1). Thus x is excluded at every anchor order. The h=4 and h=5 tail groups avoid m whenever one of their colors is absent, since none of m−2 through m−(h−1) is triangular. The full palette calculation and exact attainable totals use the same cofinite interval argument as the six-target packet.

The different-residue theorem handles c incongruent to m modulo three. For the other totals the seven conservative balanced lists contain 11,260 finite obligations. Each has an explicit homogeneous witness. There are 10,850 two-class witnesses and 410 witnesses with a third class of at most four vertices. The three last four-vertex witnesses, for (1071,17496), (1072,17497) and (1072,29485), are included in the certificate. The exact literal replay checked 219,225,120 finite edges and 51,877,030 induced class-prefix palettes. The full witness digest is `0a1e63209525f4819d0ec6bd8848f6c4f7ae8f6a8a0f5265720a14de32ede796`.

Run `node alteration-targets.mjs balanced-seven-certificate.json`. The result reproduces [balanced-seven-report.json](balanced-seven-report.json). Omitting the optional fifth profile entry still uses q₀=100. The same exported verifier reproduced every previous row and digest in the six-target packet after this extension. The constructions and verification were executed in V8 and await native Lean formalization. The primary mathematical provenance is recorded in [the four-part proof](alteration-proof.md).
