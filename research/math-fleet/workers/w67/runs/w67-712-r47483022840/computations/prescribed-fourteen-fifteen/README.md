# Exact prescribed pair codegrees at orders fourteen and fifteen

Let M(n,c) be the maximum number of triples in a tetrahedron-free three-uniform hypergraph on n vertices whose distinguished pair lies in exactly c triples. Columns start at c=0.

| n | M(n,0), ..., M(n,n−2) |
|---|---|
| 14 | 216, 217, 218, 219, 220, 220, 220, 220, 220, 220, 219, 217, 214 |
| 15 | 270, 271, 272, 273, 274, 275, 275, 275, 275, 275, 274, 272, 269, 265 |

Each entry has an explicit edge list on labels 0 through n−1. A triple is written as the sum of its three binary vertex bits. The distinguished pair is {0,1}. The replay checks all four-subsets of each listed witness and checks every four-subset and marked pair of every input catalogue word. Ordinary words index triples (i,j,k) in lexicographic order with i<j<k.

## Upper bounds

Deleting the c triples through the distinguished pair gives M(n,c)≤M(n,0)+c. Commit 681690f9b12e6ff8e4114c5661694deb47f386f4 certifies the ordinary zero-codegree maxima 216 and 270. The ordinary global maxima are 220 and 275. Together these supply the upper bounds through marks 9. The complete ordinary 219,220,273,274,275 catalogues give the remaining upper bounds for marks 10 and, at order fifteen, 11.

For order fourteen and codegree eleven there is a single old outsider z and an old family on twelve vertices. Write q for old edges and l for lost root-link slots from 55+22. Then E=88+q−l and q≤136. An E≥218 candidate needs q≥130+l and l≤6. At most l vertices are needed to cover the old link at z by spending one vertex on each defective spoke or uncovered pair. Thus the link has independence at least 11−l and ordinary degree ≤55−choose(11−l,2). From q≤M11+deg(z) with M11=102 the cases l=0,1,2,3 already have q≤102,112,121,129. The remaining cases l=4,5,6 require q≥134,135,136 and independence at least 7,6,5. On the complete E134/E135/E136 catalogues the maximum independence is 5/5/4. This rules out 218. The witness at 217 is explicit in the packet.

For order fifteen and codegree twelve, commit 5d727c04fa7c936516c73c10c271ae4b8084da9a contains the independent exact 269 upper bound and positive construction. For full codegree at either order, there can be at most one of the two rooted triples for each old pair. This gives M(n,n−2)≤M(n−2)+choose(n−2,2)+(n−2). The old cyclic constructions and the two-colour lift attain 214 and 265. The replay verifies these lifts edge by edge.

## Centre marks

The two independent algorithms compute the maximum independent set in every ordinary vertex link on all fourteen-point E219 and E220 catalogue words. The first branches on compatible destinations. The second splits the vertices in half and computes right-half independence by subset dynamic programming, then tests each independent left subset. Their complete independence histograms and sharp marked degree extrema are checked for equality.

Run `node replay.js /path/to/math-work output-directory` in a checkout whose Git object database contains every blob recorded in `inputs.json`. The supplied JSON files have no external software dependencies beyond Node.js and Git. The results are exhaustive finite computations. They do not by themselves establish the asymptotic extremal conjecture.
