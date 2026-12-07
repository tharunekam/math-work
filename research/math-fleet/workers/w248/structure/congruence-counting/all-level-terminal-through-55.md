# Universal signed terminal descent through 55

For every n≥4 the original signed word-sphere counts satisfy g_(D−1)≥g_D whenever g_D≤55. The four new fully paired sizes are 48, 50, 52 and 54. The unpaired theorem through 66 covers the intervening odd sizes and all other signed multiplicity patterns in this range. The argument at n≤1024 uses the archived original coefficients. At n≥1025 a folded projective component already supplies at least 65 right neighbors. The proof below therefore uses the integral marked chart in every possibly deficient component.

## The two possible reflection centers

An invariant finite component in the modular quotient need not have a selected fixed point when its cardinality is even. Translate it into the integral chart using any selected anchor. Its modular reflection acts on the chart as F(x)=hδ(x), where δ is conjugation by diag(1,−1). Take h to be the lift of the image of the anchor. Path lifting through the counted closed stars, as in the odd-center proof, shows that F maps the finite lifted component to itself. Its square fixes every selected source: it reduces to the identity there and the lift of the component is injective. Thus F² is a left translation fixing a site, hence it is the identity.

Consider the finite convex hull in the dual hexagon tree of the S-edges meeting the component. Its graph center is a hexagon or an edge. A fixed hexagon has three incident S-edges. The cyclic order is encoded by traversing the hexagon with the three positive T steps. A left translation preserves the handedness and δ reverses it. Therefore F acts by a reflection on the three incident S-edges and fixes one. An edge center is already fixed setwise. Translate that stable S-edge to {I,S}. The resulting F is exactly δ or Sδ, according to whether the endpoints are fixed or interchanged. The edge can be unoccupied; the census includes this possibility.

For F=δ the two open sides of the edge are exchanged. At even total size K the two fixed sites are both selected or both unselected. With their common selection bit a, choose K/2+a sites on one closed side. As before the two incoming exterior bits x,y must equal the reflected interior neighbors F,C. The combined neighborhood cost is twice the half cost minus the number of central sites counted on both sides. This last number is 2 if a=1 and x+y otherwise.

For F=Sδ the central endpoints are interchanged and each adjacent hexagon is preserved. Its two child subtrees are exchanged: on the positive side Sδ carries ST to T⁻¹ and STS to T⁻¹S. The negative side has the reflected description. Select independent child shapes of sizes i and j from one child on each side, where K=2a+2i+2j, then apply Sδ to obtain their partners. Writing C,D for the two selection bits at one child edge, its sibling bits are D,C. Its ordinary four-bit boundary state is (C,D,a,D). If the two independent child costs are s,t, the reconstructed neighborhood has 2s+2t central-excluded positions, plus both central sites if a or either nearest interior neighbor is selected. When both open sides have selected sites and the center is empty, a distance-two crossing needs nearest selected neighbors on both sides.

The implementation verifies the neighborhood size on every reconstructed matrix set and rejects disconnected results explicitly. It then tests the full three-step geodesic exposure and the two left conjugates with exactly the earlier modular trace and coordinate-gcd comparisons. For twelve fixed size/cost pairs an independent run generated all the exposed shapes by the unrestricted outer-edge grammar, tested integrally for equality to a left translate of their reflection, then compared the actual translation classes. All twelve lists agree. For example at 20 sites and right size 38 just 33 of 878 unrestricted exposed translation/reflection classes are reflection-invariant, and all 33 occur in the new centered construction. At 22 sites and right size 41 the unrestricted list has 52 exposed classes and none is reflection-invariant.

| Projective size K | Connected supports below 2K | Pass full exposure | Admit both necessary left marks within the deficit |
|---:|---:|---:|---:|
| 24 | 6,912 | 1,576 | 0 |
| 25 | 1,787 | 277 | 0 |
| 26 | 30,730 | 5,682 | 0 |
| 27 | 7,461 | 1,027 | 0 |

These are centered supports, so the table makes no assertion that different centers always yield different translation classes. Every feasible connected component is included.

## Absolute component positions

Partition K by the right-distance-two components. Use the unrestricted exposed right-neighborhood profile for preliminary lower bounds. Each pair (component cardinality, actual right-neighborhood size) with odd multiplicity must occur for a reflection-invariant component: the reflection acts as an involution on that finite family. The exact centered inventory therefore rules out a candidate whenever such a pair has no exposed representative. The remaining cases at K=24,25,26,27 all have just two components and their permitted exterior budget b=(2K−1)−|N_right| is either zero or one.

For unequal component cardinalities both components are invariant, hence use the actual centered shapes, deduplicated by left translation. At mutual distance greater than 4+2b, the two neighborhoods are too far apart for a two-step-connected left image to occupy both while using at most b exterior sites. In the few cases where the larger shape could fit by size inside the smaller neighborhood plus b sites, the checker tries every relative translation sending one of b+1 anchors to that neighborhood, both orientations, and both signs of every possible modular equality. No such embedding occurs. The larger image must thus stay at its own side with at most b exterior sites. Its right size plus b is below twice its own cardinality. The single-component left-mark calculation already excludes both marks at this budget.

For distance 3 through 4+2b, enumerate all relative placements a w b₀⁻¹ and all prospective left conjugates as in verify-separated-paired-22.cjs. The following counts sum the enumerations across the surviving component types. Counts can repeat a placement when testing different shape representatives; every required case is included.

| K | Original potentially deficient partitions | Close placement cases | Distinct-neighborhood cases counted | Admit both left marks |
|---:|---:|---:|---:|---:|
| 24 | 10 | 17,804 | 14,444 | 0 |
| 25 | 13 | 13,264 | 11,456 | 0 |
| 26 | 14 | 129,478 | 104,930 | 0 |
| 27 | 16 | 109,216 | 91,560 | 0 |

The equal-size exception is 13+13 with two 25-point right neighborhoods. Each component has odd size, and an invariant component of this size would have an even neighborhood, so the reflection actually interchanges them. If one component has integral shape A, the second is a left translate of its specific reflected shape δ(A). There are four exposed shape classes. On each of the four, all possible relative translations fail to embed A into the reflected neighborhood even with one exception. At distances at least seven the two components' left images therefore stay on their respective sides. Each 13-site shape needs at least one target outside its own 25-point neighborhood by the earlier single-component calculation. With a total exterior allowance of one, a new target produced on a side lies within distance two of that side's neighborhood, by two-step connectivity of the left image. The neighborhoods are at least five apart, so the new targets from the two sides cannot coincide. At distances three through six the four mirrored orientations give 4,442 placements, including 3,826 with disjoint neighborhoods and zero admitting both left marks. The equal-component counts are included in the K=26 row.

Thus every relevant bilateral neighborhood contains at least 2K projective sites. Both signed lifts lie in the last two word spheres at every such site; subtracting the 2K terminal matrices proves the comparison. The unrestricted original question at all ranks and all populations remains open.

Run node verify-reflected-terminal-through-55.cjs for the sharp component inventories, case-by-case placement records and class-level cross-checks, or node reflected-odd-terminal.cjs 24 for the connected even census alone.
