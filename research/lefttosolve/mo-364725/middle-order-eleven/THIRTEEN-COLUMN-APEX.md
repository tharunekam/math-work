# Thirteen nonapex columns and all ten-point four-complexes through 29 top faces

Every finite integral-acyclic four-complex on ten ground vertices extends on its own ground with a complete three-skeleton when some apex leaves at most thirteen nonapex tops after permissible nonapex free-row collapses. This holds whenever the original has at most 29 top simplices. It also holds with 30 top simplices if any is initially free. These are actual fixed-apex unit conclusions.

## The thirteen-column proof

Use the notation of PROJECTED-SIGNED-SUPPORT.md at 8334237d85bec9e903cf66ac1f62db875a7af7f8. For b=13 the previously checked active-rank test covers m≤23. For m≥24 the two-color inequality gives |O_W|+|O_(F−W)|≤17. If the ordinary graph has at least two components, every nonempty proper union of components has boundary size at most twelve; their signed lifts give a physical unit as proved in that note. If the graph is connected, any signed same-support lift of the full binary tetrahedral boundary O is enough. Its weight is odd (the total incidence is 65). All weights through fourteen were verified, so it remains to check unsignable supports of weights fifteen and seventeen.

The underlying two-color criterion holds in every dimension D. For b surviving nonapex (D+1)-sets and m active nonapex rows, the bound is (D+1)b−2m. On a double row the two incident columns belong to the same color; on a higher row the two parity indicators sum to at most d−2. Other rows cost no negative terms. If every resulting component-union boundary has a same-support ±1 lift, fill it in the integral-acyclic original and use independent binary row windows as in PROJECTED-SIGNED-SUPPORT.md. For at least two components it suffices to cover proper unions, saving D+1 in the weight bound because the nonempty complement has a nonzero D-set binary cycle of at least D+1 facets.

## Exact exceptional supports

UnsignedTetraOdd.cpp (e36b4b71880d88b4fe4802a69e199e79ab719af4) uses the same maximum-degree cone decomposition as SignedTetraFourteen.cpp, for weights 15 and 17. It traversed 106,823,421 completed candidate base sets. Of 36,354 qualifying weight-15 presentations 35,706 signed, and of 418,304 qualifying weight-17 presentations 417,080 signed. All 648+1,224 exceptions were printed, well within its output cap. UnsignedTetraCanon.py (6a644d7da6a75da67690b5c36d130f7ec08c5e8d) sorts vertices by degree and multiset of pair degree/codegree signatures, exhausts all permutations of tied labels and takes the least sorted tuple. It found exactly one seven-vertex type at each weight. The actual ordered tetrahedron masks are

    15: 39 43 53 58 60 71 75 85 90 92 102 105 108 113 114
    17: 15 23 30 43 46 51 60 77 78 85 90 102 105 113 114 116 120

ExceptionalOddFillings.cpp (ef7d61a957e398300f75be7b79015a6227a8ed03) enumerates every possible thirteen-column nonapex filling F of these O on the nine-point ground. Some vertex v avoids at most floor(4·13/9)=5 of its top faces. For every v and every such collection Q of at most five five-sets on the other eight vertices, the five-sets through v must be cones on the tetrahedra in the symmetric difference of ∂Q and O away from v. This tests every possible F of size thirteen, including those using unused vertices of the support. Equality on rows through v follows from the cone identity for cycles. The search prunes only when the current discrepancy cannot reach the required number of cones even by changing five entries at each step.

Using sorted simplex orientations, form all actual incidence rows of F. All m active rows have degree at least two, and the number z of all nonsingleton rows satisfies 2z≤65−|O|, so z≤25. With m≥24 at most one nonsingleton row can have been deleted. The code checks every resulting board, including boards that may lack an acyclic realization. It tests full binary rank by XOR elimination. In a connected ordinary graph it tries signs on all thirteen columns up to simultaneous sign reversal. If cancelling double rows connect the columns and some remaining odd row has value ±1, a spanning tree from those rows and the odd row have determinant ±1 by integer tree pivots.

| Odd weight | Filling presentations | Dense fillings | Boards | Binary rank failures | Disconnected graphs after rank pass | Verified tree units | Unresolved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 15 | 6,965 | 6,865 | 145,740 | 81,300 | 0 | 64,440 | 0 |
| 17 | 6,315 | 4,983 | 4,983 | 3,138 | 0 | 1,845 | 0 |

These presentation counts include repeated maximum-apex choices. Every rank-full physical board was certified. To replay, compile the two C++ programs with g++ -std=c++20 -O3, run UnsignedTetraOdd 17 and give its complete stdout file to UnsignedTetraCanon.py. Feed each canonical line (presentation multiplicity followed by masks) separately on stdin to ExceptionalOddFillings 13 24. The two audits exited zero.

## All original top counts through 29

If f≤27 ordinary averaging already gives h≤13. At f=28 or 29 every genuine top-collapse sequence can continue to the empty top family. A nonempty closed remainder would be binary independent and, by the all-ground five-set censuses 5ed264ae60b0e0048432bea0f5515baea8a09221 and 8069da22ec96e92e022b1053404f0e545005e506, would have 28 or 29 members and integral index three. The genuine acyclic intermediate complex has primitive integral top-boundary image: any integral chain in the rational image is a cycle on the actual old lower faces and hence an integral boundary. Thus none of the exceptional closed families occurs.

For f=28 the initial five nonapex credits from one free top save five from Σh=140. For f=29 the first two top peels save at least 5+4 from 145 by the connected-prerequisite accounting in TEN-POINT-FOUR-26.md. In each case the ten partially collapsed genuine complexes have some residual h≤13 and their selected nonapex pivots restore at that same apex. For f=30 with an initially free top, the 29-facet intermediate is acyclic and continues to peel. The first three peels save at least 5+4+3 from 150, again sufficient. No unrestricted root submission follows from this result.
