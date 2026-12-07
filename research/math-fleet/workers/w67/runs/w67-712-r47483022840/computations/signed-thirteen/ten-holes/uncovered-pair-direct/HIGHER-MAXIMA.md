# Marked maxima on fourteen and fifteen vertices

Let Z_n denote the maximum number of edges in a tetrahedron-free 3-graph with a specified uncovered pair. The thirteen-point proof gives Z_13=170. Then **Z_14=216** and **Z_15=270**; the same argument gives **330≤Z_16≤332**.

A maximum can be taken with identical endpoint links by doubling the larger link. If each marked endpoint has degree d and there are E edges, the two endpoint deletions have E−d edges each. Their unrestricted bound gives d≥E−M_(n−1). The sum over the other n−2 deletions is (n−5)E+2d and is at most (n−2)Z_(n−1).

At n=14 the full deletion sum gives 11E≤12·170+2·174, hence E≤217. At E=217 the preceding inequalities give 43≤d and 9·217+2d≤12·170. Thus d=43 and deleting an endpoint would give an ordinary 174-edge graph on thirteen vertices containing a vertex of degree 43. In the complete roster of 138 such graphs, 84 have maximum degree 41 and 54 have maximum degree 42. This excludes 217. Cloning a degree-42 vertex of an actual 174-edge graph realizes 216.

At n=15 the deletion sum gives 12E≤13·216+2·220, hence E≤270. The cyclic three-part construction on classes of sizes 5, 5 and 4 has 220 edges. Take the transversal triples and the triples with two vertices from class i and one from class i+1 modulo three. A vertex of the four-point class has degree 50. Cloning it realizes 270.

At n=16, 13E≤14·270+2·275 gives E≤333. If E=333, d≥58 and 11·333+2d≤14·270 force d=58. Deleting an endpoint would yield 275 edges on fifteen points with a vertex of degree 58. Each of the eight unrestricted ordinary extremizers is 55-regular, excluding 333. Cloning any vertex of the first one gives 330.

The two input files are the existing complete ordinary E174 and E275 catalogues in this run. Run `node verify-higher-marked.js` to check every degree, check tetrahedron-freeness of every input, and reproduce all three marked witnesses. Orders fourteen and fifteen are exact. The two-unit interval at order sixteen remains open in this calculation.
