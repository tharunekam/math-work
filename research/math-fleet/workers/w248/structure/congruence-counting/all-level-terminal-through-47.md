# Signed terminal descent through 47 and the odd reflection reduction

For every level n≥4 of the original signed problem, the last two word spheres obey g_(D−1)≥g_D whenever g_D≤47. A second result treats a connected fully paired terminal with K odd projective sites through K=31, so its signed size may be as large as 62. Connectivity here means successive selected sites are at right distance at most two. The earlier theorem covers all unpaired cases through signed size 66.

## An odd invariant component has a selected reflection center

Conjugation δ by diag(1,−1) takes T to T⁻¹ and S to its projective class. It fixes the identity, preserves signed word length and negation, and therefore preserves the projective fully paired terminal set and its right components. Any component whose size occurs just once is δ-invariant. In a δ-invariant component of odd cardinality K, the permutation δ has a fixed site x₀. Left translate by x₀⁻¹ in the modular group. The component then contains I and is invariant under the ordinary reflection δ itself, because x₀ is projectively fixed.

At n≥1025 a folded component already has at least 65 projective neighbors by the short-word systole and long-cycle argument of the mixed-terminal proof. This pays every target count used here, all at most 62. Otherwise the component with all its closed stars lifts to the integral projective chart. This lift rooted at I is exactly δ-invariant over the integers. Indeed connect each selected site to I by a chain of at most two-step segments between selected sites. Reflect the labeled chain; its reduction stays in the original component and its closed stars. Path lifting from I through the stars agrees with the integral reflected chain and reaches the designated lift of each successive selected site. This also works when a two-step segment runs through an unselected neighbor, since both edges are incident to selected stars. In the earlier embedded-chart argument a collision in this lifting would be a fold.

The only projective integral determinant-one matrices fixed by δ are I and S. Equality without the central sign makes both off-diagonal entries zero. Equality with the central sign makes both diagonal entries zero. The odd rooted component contains I, so it cannot also contain S by parity of the other reflection orbits. Its closed right neighborhood contains both I and S. Its cardinality is therefore **even**, eliminating the entire largest right-size 2K−1 computation for odd K.

## Half of the original rooted grammar suffices

Cut the hexagon tree at the central edge {I,S}. The two sides are exchanged by δ. One side including the central edge contains (K+1)/2 selected sites, with I selected and S unselected. Reuse the exact outer-edge grammar of verify-terminal-through-32.cjs, including its local terminal exposure necessity and the distance-two connection rule for empty separators. Allow all four central states (1,0,x,y). If the first hexagon carries child-edge bits (C,D,E,F), the interior T-neighbors of I and S are F and C, respectively. Their two reflected exterior T-neighbors are x=F and y=C. These additional equalities are imposed only on the central derivation. Conversely every possible symmetric lifted terminal gives one of the half derivations. If the half cost is c, the full projected right neighborhood has 2c−2 sites, counting the two central vertices only once. The verifier explicitly reconstructs every matrix, reflects the half set and rechecks both the full cardinality and this neighborhood identity.

Apply the three-step inward geodesic test on the complete reflected shape. For its actual closed neighborhood N a potential left mark with at most b=2K−1−|N| new targets must take at least one of b+1 fixed source anchors into N. Its conjugate therefore belongs to a finite list of yx⁻¹. Test rotation trace 0, translation trace ±2 and all translated targets with the integral-or-coordinate-gcd comparison at n≥1025. This retains every possible modular candidate.

| K | Half-derived supports with right size below 2K | Pass full exposure | Could retain a left rotation within budget |
|---:|---:|---:|---:|
| 17 | 4 | 2 | 0 |
| 19 | 17 | 4 | 0 |
| 21 | 88 | 20 | 0 |
| 23 | 363 | 59 | 0 |
| 25 | 1,787 | 277 | 0 |
| 27 | 7,461 | 1,027 | 0 |
| 29 | 33,288 | 4,279 | 0 |
| 31 | 145,013 | 16,271 | 0 |

The behavior at K=23 illustrates the work avoided. The unrestricted rooted grammar has 536,997,716 supports at right size 45 alone. Odd reflection excludes that entire size. In the half grammar two supports have size 42 and 361 have size 44. All 59 exposed cases have size 44, and each right neighborhood gains at least two points from every admissible left rotation. No large-gcd fallback was needed anywhere in the displayed connected certificate.

## All disconnected cases at signed size 46

For 23 projective sites the exposed component profile initially leaves only the splits 13+10, 14+9, 15+8, 16+7, 17+6, 18+5, 21+2 and 22+1. Each split has distinct component sizes, so its odd component is invariant. Rounding its right size up to an even number eliminates 13+10, 15+8, 16+7, 18+5 and 21+2. For 14+9 the nine-site closed neighborhood would have to have size 18; the half grammar has one such support and it fails three-step exposure. The only remaining possibilities are the following.

| Large sites / right size | Small sites / right size | Distances tested | Relative placements | With disjoint neighborhoods | With both marks |
|---|---|---:|---:|---:|---:|
| 17 / 32 | 6 / 12 | 3–6 | 3,192 | 2,760 | 0 |
| 17 / 32 | 6 / 13 | 3–4 | 2,528 | 1,604 | 0 |
| 22 / 41 | 1 / 4 | 3–4 | 20,768 | 13,144 | 0 |

These rows use the two actual symmetric exposed 17-site shapes or all 52 exposed 22-site shapes with right size 41. For total right size 45, no extra point is permitted in a failing configuration. At component distance ≥5 the two right neighborhoods are separated by at least three, so the connected image of the large shape under each left mark must remain in one neighborhood. The small neighborhood is too small. Containment in the large one for both marks contradicts the 17-site test above or the earlier 22-site lower search. For total right size 44 the budget is one. Beyond distance six the two neighborhoods are more than four apart. A two-step-connected large image with at most one exterior point cannot reach both. The small side has only 12 sites against 17, and the 17-site test excludes even a single left rotation with only one point outside its own 32. At closer distances the existing relative-placement verifier checks all group elements of the form a w b⁻¹, both orientations, trace candidates and modular target equalities. Its largest candidate trace is 223.

The complete small-level signed archive handles n≤1024. The conclusion at all n≥4 now follows for 46 paired elements, for unpaired terminals through 66, and for all smaller paired sizes by the prior through-45 result. At 47 at least one terminal is unpaired because negation has no fixed matrices. For the connected-only statement, sizes of at most 15 projective sites were already covered.

Run node verify-terminal-through-47.cjs to reproduce the full certificate, or node reflected-odd-terminal.cjs 23 for just the 23-site connected calculation.
