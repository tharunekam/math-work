# A smaller set of dependencies for the 16- and 17-point proof

The 228 ten-point colored patterns used in the [16- and 17-point proof](sixteen_seventeen.md) admit the following disjoint partition. Indices start at zero in the 226-row reconstruction, followed by the two independently reconstructed rows. The partition refers to the equality patterns in arbitrary injective Euclidean realizations. The concrete realizations alone would not exclude alternative realizations of the same pattern.

| Obstruction for a sixteen-point, seven-distance no-three-collinear extension | Row indices | Count |
|---|---|---:|
| Three sites on the perpendicular bisector of one fixed base | 189 of 0–198, plus 210, 212–220 and 224–227 | 203 |
| Gram rank equations force zero length or a collinear triple | 15, 16, 18, 19, 21, 28, 31, 52, 55, 184 | 10 |
| A dense cyclic core forces nine cocircular sites | 199–209 and 211 | 12 |
| Five sites in a full regular pentagon | 221–223 | 3 |

The [independent finite audit](bisector_data_audit.json) checks all 45 pair indices, every bisector witness and the uncovered rows. The ten lattice exclusions have independent exact [Gram calculations](../ten_cores_audit/review.md). The [cyclic rigidity lemma](../ten_point_cores/cyclic_partial_rigidity.md) establishes the forced circles and regular pentagons in the final two rows of the table. The [nine-cocircular obstruction](../cocircular_support/proof.md) and [regular-pentagon obstruction](../pentagon_d7/proof.md) exclude their extension to the hypothesized sixteen sites.

Amit's diameter-cycle rigidity, with its [independent exact interval verification](../diameter_ten_core/reduction.md), implies that a bare diameter cycle on thirteen sites under the seven-distance hypothesis must be a regular 13-gon. Those thirteen sites already contradict the nine-cocircular obstruction. The same obstruction rules out a hull with fourteen or fifteen vertices after the convex equality classification. The vertex-cover and ten-point classification arguments are otherwise unchanged. Neither the square-core obstruction, the eight-cocircular obstruction, nor an odd-regular-polygon extension theorem is needed for this route. As in the [full finite-cardinality manuscript](sixteen_seventeen.md), exhaustion of the ten-site catalog uses Szöllősi and Östergård’s published Table 9.
