# A minimal forbidden clean link on seven vertices

The graph has a four-clique on vertices 0,1,2,3 and three independent outside vertices 4,5,6. Their neighborhoods in the clique are respectively {0}, {1} and {2,3}. It cannot be the link of a clean 3-uniform hypergraph. Every proper induced subgraph can be such a link.

The graph occurs on vertices 0,1,2,3,4,5,13 of the independently checked sixteen-vertex example that shatters four columns and avoids the three obstructions through order six. Its adjacency masks and the exact induced embedding are included in the packet.

## Negative certificate

For a putative clean extension, introduce a pivot and 35 Boolean variables for the triples on the seven link vertices. The pivot quartets fix 25 of these bits. The other ten are free. The 35 nonpivot quartets give 175 clauses excluding one-edge and four-edge patterns, for 200 clauses including the pivot units.

The stored refutation has one binary split, 42 unit inferences and two terminal conflicts. The verifier reconstructs every clause from the graph and checks each inference. It separately enumerates all 1,024 assignments of the ten free bits and checks all 70 four-sets of the eight-vertex host. None is clean.

## Minimality witnesses

Every single-vertex deletion has a complete seven-vertex clean host witness. The verifier checks every four-set of each witness and its exact pivot link, as well as its transport from the previously verified six-vertex census.

| Deleted vertex | Canonical six-vertex graph mask | Host hyperedges |
|---|---|---|
| 0 | 119 | 17 |
| 1 | 119 | 17 |
| 2 | 1191 | 18 |
| 3 | 1191 | 18 |
| 4 | 1471 | 20 |
| 5 | 1471 | 20 |
| 6 | 1215 | 20 |

The mask convention is bit b(b−1)/2+a for edge {a,b}, with a<b. Cleanliness is preserved by taking an induced subhypergraph. Consequently the single-vertex witnesses establish realizability for every proper induced subgraph.

## Replay

Run `node verification/verify-seven-obstruction.js verification/clean-seven-obstruction.json verification/clean-links-through-six.json`.

The verifier rejects a reversed refutation unit, an altered clause, an altered source embedding and a missing witness edge. This packet proves one obstruction of order seven and makes no classification claim at that order.

## A nine-quartet proof

Write each bit using its three vertex indices. Fourteen faces are fixed by quartets containing the pivot. The nine remaining quartet conditions in the reduced proof involve just eight bits. In order, let \((a,b,c,d,u,v,s,t)\) denote faces 024, 034, 125, 135, 026, 036, 126, 136. Quartets 0126 and 0136 give \(u+s\ge1\) and \(v+t\ge1\). Quartets 0234 and 1235 give \(a+b\ge1\) and \(c+d\ge1\). The other five give \(a+u\le1\), \(b+v\le1\), \(s=t\), \(c+s\le1\) and \(d+t\le1\).

If \(s=t=1\), both \(c\) and \(d\) vanish. If \(s=t=0\), both \(u\) and \(v\) are one and both \(a\) and \(b\) vanish. Each case contradicts one of the lower bounds. Omitting any one of the nine conditions admits a solution to the other eight. The independent replay reads the edges from the original certificate, derives all 14 forced faces, and evaluates the 256 assignments. Run `node verification/verify-seven-core.js` from the problem directory.

`W390SevenObstruction.absent_on_clean_set` states the obstruction for an arbitrary uniform host and a clean subset, using membership of actual triples. `W390DeletionWitnesses.every_deletion` gives a clean uniform host with the exact punctured link for each deletion. Both modules are included in the supplementary kernel audit. Their native compilation is pending.

The theorem `W390ProperLinks.hasCleanHost_iff_ne_univ` combines both directions. For every proper subset $S$ the constructed host has vertex type `Option ↥S`, with `none` as pivot and one further vertex for each element of $S$. The full seven-vertex pattern is excluded. The finite replay checks all 127 proper subsets, 1,743 ordered pivot pairs and 770 host quartets.

## The smallest possible test family

Fix the pivot link and require every pivot quartet to be clean. Count only tests on the 35 quartets of the seven nonpivot vertices. Nine is the least number of tests that can exclude every three-uniform host satisfying the pivot conditions.

For the lower bound, six hosts each violate just one nonpivot quartet. Any excluding family must contain all six of 0234, 0246, 0346, 1235, 1256 and 1356. Label four other quartets $A=0126$, $B=0136$, $C=0236$ and $D=1236$. Five more hosts have respective violation sets $\{A,B\}$, $\{A,C\}$, $\{B,C\}$, $\{A,D\}$ and $\{B,D\}$. Meeting all five sets with two tests forces the choice $A,B$. A twelfth host violates only 0145, $C$ and $D$, so those two tests still fail to detect it. The nine-quartet proof above attains the bound.

The Lean theorem `W390QuartetOptimal.minimum_test_count` takes the minimum over all nonpivot four-set families. Its lower bound uses twelve actual three-uniform hosts on eight vertices. `W390QuartetTests.fails_exactly` specifies all of their nonpivot violations, and `W390QuartetTests.fits` specifies their exact pivot links and pivot quartet counts. Native verification is pending.

An independent enumeration fills the ten free triples in all 1,024 possible ways. Twenty nonpivot quartets are legal on every filling. Among the remaining fifteen, four test families of size nine exclude every filling. Each consists of the six forced quartets above and three of $A,B,C,D$. One further inclusion-minimal family has size thirteen. Run `node verification/verify-quartet-optimum.js` from the problem directory to reproduce the classification and the twelve witness rows.
