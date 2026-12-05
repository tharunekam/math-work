# A canonical matching on each rooted six-direction block

For any full balanced (133,3,13) geometry in MO-460505, the external planes at a point determine its entire direction design and a distinguished 13-regular graph on the 66 directions. Its 429 edges are the union of one perfect matching in each of the 143 rooted six-direction blocks. Both the matching and the two possible types of its incidence weights follow from a finite classification on thirteen points.

## Recovering the direction design

Fix the distinguished point. Each external plane contains one endpoint on each of thirteen directions. For three distinct directions let N be the number of external planes containing one endpoint on each of them, retaining the multiplicity when two physical planes have the same projected support.

If the directions do not belong to a common rooted block, each of the eight sign triples is noncollinear and spans a unique external plane. These planes are distinct because an external plane contains at most one of the two endpoints on each root line. Thus N=8.

If the three directions lie in a rooted plane Q, any external plane containing an endpoint on each meets Q in a line. Let w be the number of physical lines of Q projecting onto the specified three directions. Each such line lies on twelve external planes: in all there are thirteen planes through a line, since the 130 points off it are partitioned into sets of ten. Thus N=12w. The finite classification below gives w in {0,1,2}. The values 0,12,24 distinguish the collinear triples from those having N=8. The original six-block on any two directions consists of those two plus the four directions forming such a collinear triple with them. This recovers every block.

## The two local types

Write Q as the root and six unordered pairs of endpoints. Its twenty nonroot physical lines induce weights on the twenty triples of directions. Every direction has total weight ten and every pair total weight four. For a triple T, inclusion–exclusion gives w(T-complement)=20−30+12−w(T)=2−w(T). These equations allow one constant weight vector and twelve other vectors with ten doubled triples, in addition to the sixty realizable patterns. All sixty occur.

Every realizable vector determines a unique partition of the six directions into three matched pairs. Exactly one of the following descriptions holds.

* **Parity type.** Of the eight triples picking one direction in each matched pair, the four with one parity of endpoint choices have weight two. Their four complements have weight zero. The other twelve triples have weight one. Choosing the ordering inside the pairs only determines which of the two parity classes is named even.
* **Cyclic type.** Give the three matched pairs a cyclic order. The six weight-two triples consist of a whole pair and one representative of its cyclic successor. Their complements have weight zero. The eight transversals each have weight one.

The matching has a direct incidence test. For a given pair of directions, inspect the four local weights obtained by adjoining each of the other directions. An unmatched pair has sorted profile (0,1,1,2) in both types. A matched pair has (1,1,1,1) in the parity type and (0,0,2,2) in the cyclic type. The matching and type can therefore be read directly from external-plane incidences by dividing the corresponding N values by twelve.

On six labelled directions there are fifteen possible matchings and two choices of parity or cyclic order, giving thirty weight vectors of each type. For one fixed parity vector there are 2,560 labelled local Steiner systems and forty orbits under independent swaps of the two endpoints in each direction. For a fixed cyclic vector there are 1,280 such systems and twenty sign orbits. In every signed system each direction occurs in a weight-one triple. Fixing its sign on the first such triple normalizes the six swaps uniquely.

## Global counts

Each direction is on thirteen rooted blocks because its other 65 directions are partitioned among them in sets of five. Each supplies one matching partner. A pair of directions lies in exactly one block, so the partners are distinct. This gives degree thirteen and 429 edges. Every direction has fifty-two ordinary neighbours with profile (0,1,1,2). On the 2,926 physical lines of a full geometry, one can likewise join intersecting lines when they are matched at their intersection. This gives a simple 39-regular graph: each of a line's three points supplies thirteen distinct neighbours.

If h of the 143 rooted blocks have cyclic type, the full distribution over the 45,760 triples of root directions is as follows.

| External plane count N | Number of direction triples |
|---|---:|
| 0 | 572 + 2h |
| 8 | 42,900 |
| 12 | 1,716 − 4h |
| 24 | 572 + 2h |

The sum of the last column equals 45,760 and its N-weighted sum equals 1,320 times 286, as required by double counting. The simultaneous enumeration at all thirteen choices of a root inside one plane gives two profiles: either thirteen cyclic roots with zero antipodal line pairs, or six parity roots with zero, four parity roots with one, and three cyclic roots with two. In the cyclic case with two antipodal pairs, their projected triples share a whole matched pair. Consequently the sum, over all roots of a full model, of the number h of cyclic blocks plus the number of antipodal pairs in the rooted blocks is exactly 19,019.

## Reproducible finite classification

For constructive gluing searches, canonical-signed-charts.json gives the complete twenty or forty normalized signed choices for one labelled representative of each type, including the decoding of every physical triple ID. Run `node enumerate.mjs --representatives` to reproduce it. Transport its rays by a permutation to obtain any desired matching and parity or cyclic order; then apply six independent endpoint swaps. This parametrizes every possible signed local plane with the chosen unsigned incidence vector.

Run `node enumerate.mjs --all-roots`. The twenty nonroot triples of a labelled rooted plane exactly cover the sixty nonvertical endpoint pairs using 160 possible physical triples. The search always takes an uncovered pair with the fewest available rows. It enumerates 115,200 completions and checks their multiplicity vectors against the sixty independently generated matching templates. For each signed completion it calculates the endpoint-swap normalization and the antipodal triples; with the flag it also reroots the physical table at every point. The separate calculation in matchings.mjs checks all 59,049 vectors permitted by the complement relation before filtering the fifteen pair-balance equations. checked.json gives the complete category counts. These constraints apply without an automorphism assumption or a choice of an existing 66-direction catalogue design.

## The cubic graph inside each 13-point plane

Within a physical plane Q put an edge between two of its 26 lines when they meet at a point and the local matching at that point pairs their directions. Every vertex has degree three, one partner through each of its points. The graph is connected in both possible thirteen-root profiles. With three cyclic roots it has exactly three triangles. These three cyclic roots lie on one physical line, giving a distinguished axis intrinsic to Q. With thirteen cyclic roots the graph is bipartite. Its two parts each contain thirteen physical lines, and three lines of each part pass through every physical point. The parts can be named intrinsically: count the roots outside a given line where its three projected directions include a matched pair. This count is three on one part and nine on the other. In the three-cyclic-root case the axis is the unique line for which that count is zero.

Run `node plane-graphs.mjs` for the connectedness, triangle, bipartition, axis and line-flag checks on every one of the sixty representative systems. The exhaustive reconstruction transports these calculations to all labelled systems.
