# Exact uniform fourteen-colour maximum

A symmetric rule on 14 equally weighted colours accepts an ordered triple if the corresponding multiset is admitted. It is tetrahedron-free when no four-position word has all four of its triples admitted. Its largest accepted density is **1515/2744**, by the fleet’s exhaustive finite computations. The cyclic 4,5,5 construction attains this value. An independent full Lean verification of the finite calculation remains open. The upstream problem asks for explicit Turán densities for every pair of uniformity and clique order in its stated range.

## Reduction by the number of ordinary triples

Let E be the number of admitted triples of distinct colours. Let i→j mean that the multiset i,i,j is admitted, and let A count these arcs. The word i,i,i,i rules out monochromatic triples; the word i,i,j,j rules out opposite arcs. Every ordinary triple contributes six ordered triples and every arc contributes three. Write B=2E+A. The witness in results.json has E=220, A=65 and B=505. The checker tests all 38,416 ordered quadruples of the witness.

It suffices to rule out B≥506. Each pair of outgoing arcs at one source forces the ordinary triple on the same colours to be absent. A given ordinary triple has at most one such source. Writing dᵢ for the number of arcs from i gives E+Σ binom(dᵢ,2)≤364. Balancing the dᵢ minimizes the sum at fixed A and excludes B≥506 at every E≤217. The separate ordinary tetrahedron-free upper bound is E≤220.

* At E=220, an exact search for 66 arcs is empty on each of 286 distinct representatives, in 74,818 search calls. The 286 masks agree with Markström’s published enumeration of optimal (14,11,10) coverings and are also exhaustive by the independent predecessor construction below. The bitwise comparison to the historical designs and the invariant distinguishing all 286 representatives are in historical-coverage. The proof ruling out E≥221 alone does not establish this membership list.
* At E=219, delete a vertex retaining the most ordinary triples. Its thirteen-vertex ordinary family has 173 or 174 edges, with 13,577 and 138 possible isomorphism types respectively. The row capacities and forced missing pairs involving the deleted vertex exclude 69 arcs and reduce the 68-arc search to 1,461 parents. The two simultaneous arc bounds exclude all 136,843 remaining subsets in 410,721 calls. See README.md and results.json.
* At E=218, convexity gives A≤71. The incident-fork and blank-degree calculation in README.md rules out A=71. To attain 506 we would need precisely A=70, and every ordinary vertex degree must then be at least 46.

## Exhausting the 218-edge case

Let h count missing ordinary triples without an outgoing fork. In this case h=6−Σ(dᵢ−5)²/2, so h≤6. A fork-covered restriction has at most as many blank pairs as colours. The cover arguments in blank-pseudoforest.md exclude h≤2. The independent argument in three-exceptions/RESULT.md treats all twelve possible three-triple intersection patterns and 1,637 completed blank graphs in the residual disjoint case. It proves h≥4. Its application of the fifteen-colour upper bound uses the earlier affine estimate in ../uniform-fifteen/RESULT.md, derived from the coarser bound B≤506 at fourteen colours. There is no dependence on the conclusion proved here.

The link-independence, fork-increment and arc-compatibility tests in sparse-induced-subsets prove that every induced eleven-set spans at most 100 ordinary edges and every twelve-set at most 133. The ordinary degree lower bound gives at most 172 on thirteen vertices. At each order choose a one-vertex deletion retaining the largest number of ordinary triples. If the parent has n vertices and e triples, at least ⌈(n−3)e/n⌉ triples survive. Together with the ordinary maxima at 9 and 10 this forces the chain

| Number of colours | 14 | 13 | 12 | 11 | 10 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Number of ordinary triples | 218 | 172 | 133 | 100 | 73–75 | 52–54 |

The native search takes every qualifying nine-vertex skeleton, every admissible orientation consistent with the necessary final-degree and fork bounds, and every allowable extension in the reverse chain. Given one new vertex, it enumerates disjoint incoming and outgoing neighbour sets. It then enumerates every allowed link of the required size. An old ordinary triple must lose at least one of its three link pairs, and every forced absent pair is omitted. It tests the maximum-size deletion condition, the remaining arc and fork budgets, and the old and new forbidden quadruples. Symmetry pruning uses actual root automorphisms and their point stabilizers. Thus any example at fourteen would produce at least one surviving twelve-colour extension. The ordinary nine-colour roster and the eleven-colour high-density input also have independent generators in ordinary-nine-independent and ordinary-eleven-independent.

| Native search measure | Count |
| --- | ---: |
| Nine-vertex roots with 52, 53, 54 edges | 1,337 + 26 + 2 |
| Initial orientation search nodes | 360,523,491 |
| Feasible labelled orientations at the roots | 3,026,289 |
| Nine-colour orientations after the symmetry reduction | 949,077 |
| Ten-colour oriented extensions | 506,823 |
| Eleven-colour oriented extensions | 474 |
| Preliminary direction choices tested at eleven | 574 |
| Twelve-colour extensions | 0 |

All 1,365 root IDs were reconciled. The final tree at sparse-extensions/final is `5e0ca4be66b85554dbfe25bff2945425ac2dfc0a`. It holds the complete per-root records, manifest and replay scripts. The checker blob is `1efc1a1f2c6c34ab88e42872a876532c43404466`. The sixteen-shard hosted replay uses this exact tree and compares every per-root counter to the baseline. The recorded native conclusion does not rely on that additional run finishing. Separate five- and six-exception deductions remain available in remaining-defects and regular-case.

The three ordinary edge ranges and the exhaustive residual search establish B≤505. The witness has ordered density 3·505/14³. Cloning colours also gives this upper bound throughout the weight lattice with denominator fourteen.

## Ordinary input coverage

The 286 fourteen-vertex optima use Markström’s published count and the bitwise and isomorphism audit in historical-coverage. The size-173 list at thirteen is an unrestricted native enumeration. A largest twelve-vertex deletion of any 173-edge family has at least ⌈10·173/13⌉=134 edges. The generation manifest `829a8e92018ecf4d7aa63b574b34783fe6fc6ea3` and C enumerator `44eed3377a81021d6c257bb5e0e62801ada9cdf7` process all 4,974 eligible twelve-vertex parents. The pair pruning uses the eleven-vertex upper bound 102. The generation completed 41,304,982 search nodes and 100,351 labelled positive links, yielding 13,577 isomorphism classes. The source archive `242efcc19fbba5e854758aaa7a0c65c9893f4fb3` preserves the packed masks, constructive isomorphism witnesses and output. The mask file has SHA-256 `1f02276acd28521b396c01ef25d4b48f2d1b4ca859b5078ae961e2faf4c2e2c7`. Direct decoding finds 1,892 families with minimum codegree three and 11,685 with minimum codegree four. The independent twelve-vertex regeneration in ordinary-twelve-independent establishes the 4,881, 89 and 4 preceding class counts using 5,388,614 search nodes. The independent fourteen-vertex generation below discharges the historical completeness premise.

As a separate verification of the last search layer, endpoint-classes supplies explicit isomorphisms from all 474 eleven-colour endpoints to 109 classes. A direct ternary scan over all 19,309,023 assignments to the next colour leaves 104 after size and degree cuts and zero after exact ordinary link tests.

## Independent generation of all optimal ordinary fourteen-vertex types

Every ordinary 220-edge family has a maximum deletion with 173 or 174 edges. The native ordinary upper bound at thirteen is 174. The complete 173 and 174 parent enumerations feed a new link search. For each ordinary parent it enumerates exactly the edge count needed in the new vertex link, forbids covering all three pairs of an old triangle, and enforces the minimum ordinary degree implied by choosing a maximum deletion. It verifies every emitted family by reconstructing its triples and checking an explicit bijection to its reported class. The original published masks serve as names for the classes. Every reported type also has an individual attaining orientation with 65 arcs.

| Parent edges | All parent types | Search nodes | Parents with a positive link | Labelled outputs | Distinct output types |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 173 | 13,577 | 6,978,045 | 84 | 188 | 12 |
| 174 | 138 | 9,197,792 | 132 | 1,619 | 274 |

The two output sets are disjoint. Every one of the 1,807 labelled outputs maps to a reported type, and every one of the 286 types occurs. The ordinary numerical exclusions at E13=175 and E14=221 were also independently replayed (492,309 and 225,426 nodes). The complete source, records and verifier are in ordinary220-generation/final, immutable tree `cd2e3863dbaaadd968f67032225cb932be7b015f`. The resulting finite fourteen-colour bound and its fourteen-to-fifteen score consequences are independent of the completeness claim in the historical table. Their full Lean verification is still pending.
