# Signed count on thirteen vertices

Every thirteen-vertex oriented tetrahedron-free template in this calculation satisfies **E−H≤160**, where E counts ordinary triples and H counts absent triples without an outgoing fork. This is a computational finite bound for the template. The root conjecture requests an explicit limiting ordinary density for every k>r>2.

## Exhaustion by hole count

The twelve-point bound E−H≤124 gives 10(E−H)≤13·124 by single deletion, so the only possible violation is E−H=161. The seven-hole calculation proves 3(E−H)−H≤475, so any violation has H≥8.

| H | Required ordinary count | Exclusion |
|---:|---:|---|
| 8 | 169 | The eight-hole packet checks 305 incidence patterns. Its marked regularity prerequisite is completed by the unrestricted E100/H6 audit. |
| 9 | 170 | The marked E131/H7 and E132/H8 searches reduce the problem to nine hole labels. Signed subset ceilings exclude every simple hole system. |
| 10 | 171 | The complete ten-hole packet excludes larger deletions, fixes the degree profile and checks the remaining matchings. |
| 11 or 12 | 172 or 173 | The unrestricted twelve-hole census on thirteen vertices gives E≤171. |
| 13 | 174 | All 138 unrestricted E174 ordinary graphs fail even the H≤13 orientation threshold. |
| At least 14 | At least 175 | The unrestricted ordinary maximum is 174. |

The seven-hole packet and its predecessors are under seven-hole-exclusion, six-holes and five-holes. The remaining source packets are under eight-holes-terminal, nine-hole-irregular-deletions, ten-holes and high-hole-budget. The eleven-point archive audit is in the run's verification/eleven-point-direction-audit directory. The previously flagged E100/H6 scope issue and its resolution are in verification/E100-H6-provenance.md.

## Connection to Lean

FleetHelpers.ThirteenSignedEnvelope.signedBound combines the hypotheses in the table. Among the ten-hole modules, TenHoleHereditaryBounds derives the four orbit contradictions from hereditary signed subset constraints. TenHoleOrdinaryBounds gives an independent derivation from the ordinary edge total, induced ordinary upper bounds, vertex degrees and pair codegrees, evaluating all 276 possible non-hole triple indicators per orbit. TenHoleMatchingRoster classifies every degree-compatible labelled matching under the signed subset constraints using kernel reduction. The native computation and the 4.36.0 comparison receipts are distinguished from replay on the 4.33.1 compiler in verification/receipts.

Single-deletion averaging now gives integer signed upper bounds 203, 253, 311, 377 and 452 at orders 14 through 18. These concern the signed quantity E−H. The proof of the original limiting density remains open.

A second ordinary calculation proves that every thirteen-point tetrahedron-free family with 171 or more ordinary triples covers every pair. The maximum with an uncovered pair is 170, attained. After the ten-hole structural argument forces an uncovered special pair, this ordinary bound excludes its required 171 ordinary triples. See [the classification and replay](ten-holes/uncovered-pair-direct/MARKED-MAXIMA.md).
