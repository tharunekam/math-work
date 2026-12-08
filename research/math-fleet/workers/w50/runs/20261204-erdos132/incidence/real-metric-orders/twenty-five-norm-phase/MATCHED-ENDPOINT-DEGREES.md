# Fixed radii among endpoints of planar diameters

Let S be a finite set of distinct Euclidean points, let D be its positive diameter, and let V be the points incident to an edge of length D. For every A∈V and every 0<r<D, **at most two points of V are at distance r from A**. In particular the graph on V for any fixed non-diameter distance has maximum degree two and at most |V| unordered edges.

## The semicircle argument

Translate A to the origin and choose a mate A′ at distance D. Use the direction A′ as the positive horizontal axis. Every other site Y has positive horizontal coordinate: the inequality |Y−A′|²≤|A′|² implies 2Y·A′≥|Y|²>0.

Suppose there are three radius-r neighbors B,C,E in V. They lie on the open right semicircle and therefore have distinct vertical coordinates. Order them with C between B and E in vertical coordinate. Let P be the intersection of the segment BE with the horizontal line through C. It is a strict convex combination of B and E, so |P|²<r² by strict convexity. Both P and C have positive horizontal coordinates and the same vertical coordinate; hence P_x<C_x. For any nonzero site Y the strict inequality Y_x>0 now gives

C·Y > P·Y ≥ min(B·Y,E·Y).

Since B,C,E have equal squared norm r², this implies |C−Y|²<max(|B−Y|²,|E−Y|²)≤D². Also |C−A|=r<D. Thus C has no diameter mate, a contradiction.

If every point of S is a diameter endpoint, every non-diameter distance is therefore rare (occurs at most |S| times). The diameter is rare by the planar diameter-edge bound. At least five distinct planar points determine more than one distance, so such a configuration has at least two rare distances.

## A matching with distinct midpoints

Suppose 2t selected sites form t disjoint diameter edges and these t edges are the only diameter edges **among the selected sites**. For t≥2, any system of these edges with at least two distinct midpoints determines at least t different non-diameter distances among its endpoints.

There are 2t(t−1) non-diameter pairs among the selected points. Each distance occurs at most 2t times by the degree bound, so at least t−1 distances occur. If exactly t−1 occur, each occurs 2t times and has degree two at every selected point. At each point the squared distances to the selected sites are therefore the same multiset: one zero, one D² and exactly two copies of each of the t−1 other squared distances.

Write O for the centroid of the selected sites. The identity Σ_Y |X−Y|²=2t |X−O|²+Σ_Y |Y−O|² implies that every selected point lies on the same circle centered at O. Fix X. For any non-diameter length, its two distinct neighbors on this circle are exchanged by reflection in the radial line OX: the intersection of the two circles consists of these two points and is symmetric in the line of centers. Their sum relative to O is parallel to OX. The relative vectors of all selected points sum to zero, so the unique diameter mate of X lies on OX as well. It is therefore the antipode of X. This holds for every selected point and forces all t midpoints to equal O, a contradiction.

If S consists of these 2t selected sites and q≤2 other sites, assuming all non-diameter lengths abundant would require at least t(n+1) non-diameter pairs with n=2t+q. There are at most n(n−1)/2−t such pairs. Their difference n(n−1)/2−t−t(n+1) is −3t for q=0, −2t for q=1, and 1−t for q=2. All are negative for t≥2. Therefore at least one non-diameter distance is rare, in addition to the diameter.

## Four separate degree bounds at a stable F25 place

Suppose the selected t diameter edges have different normalized residue digits, with both ends of each edge in the same digit. Cross-digit squared distances are units, whereas D² has positive valuation. Thus there are no other diameter edges among the selected endpoints. Their midpoints reduce to their respective digits because 2 is a unit; in particular they are distinct.

Let T be their t-element residue support and Q(x,y)=x²+2y². For norm h=1,2,3,4 define

Δ_h(T) = max_(a∈T) # {b∈T : Q(b−a)=h}.

A selected endpoint in digit a has two distinct selected neighbors for each such b. A fixed true squared distance contributes at most two selected neighbors. Hence the number of distinct true cross lengths in bank h is at least Δ_h(T), and the total number is at least max(t,Σ_h Δ_h(T)). This deduction applies even when the remaining sites have arbitrary residues or belong to additional diameter pairs.

Consider the case of precisely one segment at each of the t marked digits, and exactly one additional site at each of the other s−t occupied digits. Then n=s+t. If all cross distances were abundant, their number would be at most floor((n(n−1)/2−t)/(n+1)). The checker matches the two inequalities for all 2≤t≤s≤25. It visits all t-subsets up to translations, scaling by a nonzero field element and conjugation. Each subset can be normalized to contain 0 and 1 by choosing two of its elements. The 1,200 group elements permute the four norm banks and preserve the sum of their maximum degrees.

| t | Min. sum of bank maxima | Largest occupied support excluded by these bounds |
|---:|---:|---:|
| 2 | 1 | 4 |
| 3 | 2 | 5 |
| 4 | 3 | 6 |
| 5 | 4 | 7 |
| 6 | 5 | 8 |
| 7 | 8 | 11 |
| 8 | 8 | 10 |
| 9 | 9 | 11 |
| 10 | 9 | 12 |
| 11 | 12 | 15 |
| 12 | 13 | 16 |
| 13 | 14 | 17 |
| 14 | 16 | 20 |
| 15 | 17 | 21 |
| 16 | 18 | 22 |
| 17 | 19 | 23 |
| 18 | 19 | 22 |
| 19 | 22 | 25 |
| 20 | 22 | 25 |
| 21 | 23 | 25 |
| 22 | 24 | 25 |
| 23 | 24 | 25 |
| 24 | 24 | 25 |
| 25 | 24 | 25 |

For each row every support from t through the last column is excluded. In particular, whenever 19 or more of the occupied digits carry one diameter pair and all remaining digits carry one singleton, two rare distances are guaranteed for every possible support size up to 25, including all geometric configurations subject to those hypotheses. This computation does not presume that a general many-site chart has that diameter-matching structure.

Run `node matched-endpoint-degrees.mjs`. The companion JSON gives one attaining digit set with its four bank maxima and the complete orbit counts at each size. This is a conventional geometric proof and exact finite census; the full statement has not yet been checked in Lean.
