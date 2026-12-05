# Lean declarations for the seven-site case

The kernel checks the following pieces of the exact elimination and the diameter-graph argument. They use the same squared Euclidean distance and plane type as the earlier five- and six-site files.

| Source | Mathematical statement |
| --- | --- |
| AnchorRatios.lean | Four anchors using two squared lengths in ratio x>1 force x ∈ {2, 3, 2+√3, (3+√5)/2}. |
| AnchorGram.lean | Both a single site's anchor code and the difference of two sites' codes satisfy the appropriate determinant-cleared norm identity. Scaling all squared lengths by k multiplies the residual by k³. |
| SevenBezout.lean | A polynomial combination of geometric constraints that evaluates to a nonzero real excludes that realization. This covers elimination of factors supported at the three inadmissible values y=0,1,x. |
| EquilateralCode.lean | With an equilateral anchor triple of squared side a, two other prescribed distances of squared length a force the third squared length to be 0 or 3a. |
| EquilateralCertificate.lean | The code pair (y,y,y), (1,y,y) over a unit equilateral triangle gives an explicit polynomial contradiction. |
| DiameterColumns.lean | Two pins with two prescribed length classes force three possible horizontal coordinates. In the residual five-cycle layout, two central diameter edges from the upper site force a longer edge from the reflected lower site. |
| EquilateralTwo.lean | With squared lengths 1 and 2, a unit equilateral triple admits no fourth anchor. Across all 27 extension codes, four possible polynomial conditions constrain the third squared length y>2. |
| SquareExtension.lean | For all 81 squared-distance codes of an extension to a unit square with allowed classes 1, 2 and y>2, the extension lies on a perpendicular bisector of a side. A separate inequality controls opposite bisector arms. |
| TwoPattern.lean, ReindexSquare.lean | The 64 edge-label assignments for four anchors at ratio 2 reduce to the three perfect matchings. Explicit permutations put any assignment in square order. |
| SquareDirections.lean, SquareArms.lean | A third extension to a centered unit square forces two sites on opposite rays at more than the diameter. All four directions are checked. |
| SquareChart.lean, ScaledSquare.lean | Three anchor distances define an exact scaled coordinate chart. The final theorem ratio_two_seven_impossible eliminates the entire squared-ratio-2 branch, at any scale and orientation and for any ordering of the anchors. |
| ThreePattern.lean | At squared ratio 3, a four-anchor configuration has either a single long edge or a triangle of long edges. |
| QuadraticShapes.lean, QuadraticMasks.lean, RemainingAnchors.lean | At the irrational ratios, vanishing of the determinant gives an explicit permutation onto one of two adjacent-edge masks or the four-vertex path. |
| CenteredMoments.lean, ScaledMoments.lean, CenteredTriangleCode.lean | At arbitrary scale, the two centroid moment identities reduce 81 extension codes to permutations of (1,1,4), with normalized squared radius 1 and diameter 4. |
| TwoTripleBudget.lean, CenteredTripleBound.lean | The squared triangle side 3a can occur only within the two triples. Its length has upstream unordered-pair multiplicity at most six and is rare for seven sites. This excludes the long-triangle anchor orbit at ratio 3. |

| RhombusCode.lean | Kernel checked: unit rhombus chart and metric identities, all 81 extension codes, and the six-site triple budget. |
| IrrationalCertificateCore.lean, IrrationalAdjacent.lean, IrrationalComplement.lean, IrrationalGolden.lean | Kernel checked: exact residual identities and all 243 rational polynomial certificates. |
| GoldenNonfree.lean | Kernel checked: the three admissible nonfree golden polynomials cannot simultaneously vanish in any pair. |

New candidate modules (not included in the green receipt): IrrationalPairObstructions, IrrationalCodeTables, IrrationalChartTriples, IndependentFour. Their checking and integration are the next step.

The exhaustive ordinary proof is in [seven-certificate.md](seven-certificate.md). To complete the algebraic Lean route, prove that four anchors exist under a seven-site failure, represent every remaining site by a code, and supply a checked finite exclusion for the remaining ratios 3, 2+√3, and (3+√5)/2. The Python search computes over exact fields, but its stdout is not a Lean proof of exhaustive coverage. The alternative [diameter graph argument](diameter-graphs.md) gives a route that avoids polynomial enumeration; its finite graph and convex-geometric case splits also require formal proofs.

## Subsequent checkpoint

- Full green job 47463191067: 66 modules, 358 distinct axiom reports; rhombus table, all 243 rational certificates and golden disjointness verified.
- Partial job 47463513346: 68 modules, 369 distinct allowed-axiom reports. IrrationalPairObstructions and IrrationalCodeTables individually green; chart comparison elaboration failed. Repair cec551e uses decidable simplification.
- Candidate integration: IrrationalGeometry (three irrational point exclusions), IndependentFour (40 representatives, 418 insertion entries), EquilateralMatching (exceptional graph obstruction), SevenEdgeBridge (upstream multiplicity and conditional anchor extraction). Check all before claiming closure.

## Subsequent seven-site composition

[Partial checker receipt](receipts/47469524144-partial.txt) for ed2bd7e records 72 successful compiler exits and 396 distinct clean axiom reports. IndependentFour and EquilateralMatching now pass individually. ScaledIrrational failed on reversed finite-index distances and normalized composition elaboration; SevenEdgeBridge failed on an unsimplified empty-list membership; SevenFrequency failed on ordering of implicit proof goals. These were repaired in ce3fd0d. The new SevenMain module in fae8d7c constructs the disjoint four-plus-three partition, joins its finite enumerations, and composes the square, both irrational orbits and both ratio-three cases into the candidate seven-site theorem. It is not yet checked. [Repair CI](https://github.com/tharunekam/math-work/actions/runs/47474741178); [composition CI](https://github.com/tharunekam/math-work/actions/runs/47474878665). Both unrestricted root assertions remain open.
