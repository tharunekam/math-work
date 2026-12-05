# Rank-three families in the normalized cube graph

This continuation starts from the four-pivot graph in `pivots.json`. Its additional input is `rank/points.json` at SHA-256 `d5610d833582c0751a13efd33d10f707ea9f9c2b64f8e2322f6f0d0b6bd3777b`. The file records denominator-bounded points on 56 diagonal cubics and six sets of three certified independent rational points. One of the six twists is Boyer’s previously known 1,147,627 example.

For each certified triple the search evaluates the entire coefficient box from −2 through 2 in all three coordinates. Negating the entire coefficient triple interchanges the two projective coordinates, so only one representative of each simultaneous-sign pair is needed. The projective addition formulas and every resulting curve equation use integers. The search also includes all recorded primitive points through denominator 256 on the 56 twists.

First, on each curve, any two representations of the form `u³−v³=Dc³` produce an equal-sum quartet after clearing denominators. The six boxes contribute 244 positive-difference representations, the denominator search contributes 139, and their union contains 357 across all twists. The 5,232 nondegenerate quartets add 20,188 new normalized edges. Their endpoints give 437,274 newly available wedges, of which 127,961 have nonpositive closure radicand. Integer cube tests find no positive closure among the other 309,313. The resulting 407,088-vertex, 363,792-edge graph has no four-cycle.

Second, two solutions of the form `u³+v³=Dc³` with all three coordinates positive give another equal-sum quartet. These are tested separately against the graph containing all the positive-difference edges. All four pivot presentations are included for each nondegenerate quartet in both stages. The 138 distinct positive sum representations yield 1,347 quartets and 5,388 new edges. Each of these edges is an isolated two-vertex component in the union, so they add no wedges. The completed graph has 417,864 vertices and 369,180 edges. Removing vertices of degree one and their incident edges repeatedly leaves the empty graph. This certifies a forest of 48,684 connected components.

```sh
python3 rank_grid.py --bound 2
python3 rank_grid.py --bound 2 --audit
python3 positive_sum_grid.py --bound 2
python3 positive_sum_grid.py --bound 2 --audit
```

The four commands reproduce `rank-grid-2.json`, `rank-grid-2-audit.json`, `positive-sums-2.json` and `positive-sums-2-audit.json`. Each audit prunes the graph to its 2-core and checks closure using a reduced rational fraction and binary-search cube roots. It shares the graph constructor with the primary search. These bounded searches concern the displayed families of rational points.
