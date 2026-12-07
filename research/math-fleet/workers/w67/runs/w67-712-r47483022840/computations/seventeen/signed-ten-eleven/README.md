# Signed ordinary and exceptional-triple bounds from ten and eleven vertices

An induced subset retains all ordinary triples and all exceptional triples (holes) that lie on it. The ordinary triples avoid the complete four-vertex 3-graph, and the directed arcs allow no opposite pair and no fork inside an ordinary triple. This packet builds on the nine-point E−2h≤48 packet 2809793befe430531ad4b72ccc1a539b9d069ba1.

## Ten points

The earlier inequality gives E−2h≤68 on ten vertices. If equality holds then E≤75 leaves only (E,h)=(68,0),(70,1),(72,2),(74,3). The last case fails the complete ordinary E74 census: its minimum hole count is four. We decide the other three by directed extension.

An E68/h=0 ten-set has a nine-point maximum deletion with E≥48. The previous h=0 nine-point cap is 48. An E48/h=0 nine-set requires an eight-point maximum deletion with E≥32, and the E32 parents require seven-point E≥20. The maximum-deletion recursion yields 57 E48/h=0 types. All fail as parents for E68/h=0.

An E70/h=1 ten-set with nine-point maximum deletion at most 49 would have three deletions containing no holes, each with E≤48, and seven further deletions with E≤49. This gives 7·70≤3·48+7·49=487, impossible. Thus an E50/H≤1 parent is required. Its maximum deletion has at least 34 edges. Directed extension from the E34 and E35 eight-point parents yields precisely 75 such E50 types, all failing the E70/h≤1 extension.

For E72/h=2, a nine-point maximum deletion has at least 51 edges. The unconditional H≤2 cap at nine is 52 and all 22 possible E52/H≤2 parent types fail. Suppose instead the maximum is 51. If the two holes meet on k vertices, there are k deletions with zero holes, 6−2k with one and 4+k with two. Their respective caps are 48, 50 and 51 in this case, so 7·72≤48k+50(6−2k)+51(4+k)=504−k. This forces k=0 and all six one-hole deletions to have exactly 50 edges. All 75 E50/H≤1 ordinary types also fail as parents for E72/H≤2, even when the new vertex is allowed to have any ordinary degree.

Consequently E−2h≤67 at order ten. Deletion averaging with an integer floor gives 92,122,158,201,251,308,374 at orders eleven through seventeen.

## Eleven points

On ten vertices the ordinary sizes 73,74,75 have exact minimum hole counts 4,4,6. Combining these with the low-hole results gives E−h≤70, with equality possible only at E74/h4. In detail, h=0 gives E≤67, h=1 gives E≤69 and h=2 gives E≤71. At h=3, E≤72; at h=4,5, E≤74; for h≥6 the absolute cap E≤75 suffices. Deletion averaging first gives E−h≤96 on eleven points.

If the eleven-point score is 96, at least nine of its ten-point deletions have score 70 since 11·70−8·96=2. Each then has exactly four holes. For h<4 that is impossible. For h=4, all nine deleted vertices would avoid the holes, confining every hole to at most two vertices. For h=5,6 the ambient ordinary size would be 101 or 102, whose verified minimum hole counts are 7 and 9. Higher h violates E≤102. Thus E−h≤95 at order eleven, giving successive bounds 126,163,207,258,317,384 at orders twelve through seventeen. E404 on seventeen vertices therefore requires at least twenty holes.

## Reproduction

Run `python3 verify-ordinary.py` and compare stdout with ordinary.json. The script compiles the included C and C++ sources in a temporary directory. It reconstructs every high ordinary roster used here from exhaustive enumeration on five vertices, checking supplied representatives by exact isomorphism in both directions. The independently regenerated twenty-two E52/H≤2 seeds are checked against e52-h2.json. Native seed generation also checks exact minima for E73,74,75 and E101,102.

Run `node verify-directed.js` and compare stdout with directed.json. Every old row, including singletons, is enumerated. A disjoint outgoing and incoming set specifies every possible extension of the orientation. These force all pairs corresponding to new forks. All other new triples may be ordinary or additional holes. The exact-decision routine checks whether the specified number of extra holes can hit all completed old ordinary triangles: it chooses an uncovered triangle, branches on its three pairs, and repeats within the exact budget. Unused omissions may be chosen arbitrarily among remaining candidate ordinary pairs. This latter decision searches every vertex degree, covering even nonmaximal deletion roots. The small roster-producing routine checks all new holes explicitly and requires a minimum-degree new vertex to enumerate all maximum-deletion parents. Full labelled and unlabelled counts appear in the native stdout. The two integers representing a link cover all pairs in the order-nine parents used by the decision routine.
