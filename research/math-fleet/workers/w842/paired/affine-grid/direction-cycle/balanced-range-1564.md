# Fifty-eight forbidden palette sizes and the consecutive range through 1,564

For every integer m in the first column below and every integer c>m there exists an exact c-edge-coloring of the countably infinite complete graph such that no infinite induced complete subgraph has exactly m colors. Together with the preceding explicit roster and credited triangular families this gives every m from 3 through 1,564.

| New target values, inclusive | Number of targets |
| --- | ---: |
| 1157–1167 | 11 |
| 1252–1265 | 14 |
| 1353–1365 and 1368 | 14 |
| 1456–1472 and 1475–1476 | 19 |

## The construction at every total

For each target the certificate records a tail shift h, an excluded support count r on S anchors, and a starting order q₀. The [balanced construction](balanced-six.md) and its [alteration model](alteration-proof.md) give disjoint four-role supports, with no two supports sharing a recolored edge. Inside a set of s anchors the number of colors is T(s)−2F, where T(s)=s(s−1)/2 and F is the number of fully selected supports. At most r−1 supports lie in any S anchors.

Put x=m−h. For every profile the verifier checks T(S−2)<x, that T(S−1) has parity opposite to x, and that T(S)−2(r−1)>x. These inequalities exclude x at orders through S and, by monotonicity of the palette under inclusion, at every larger order. The tail-attachment check also excludes m when a group is absent. The resulting exact attainable totals use the finite balanced capacities up to the certified cutoff and the uniform alteration inequality above it. The [different-residue theorem](../../modulo-three/README.md) covers all totals incongruent to m modulo three.

## Finite witnesses

For the remaining totals the 58 profiles have 99,397 obligations. Two classes suffice in 97,328 cases. The other witnesses use a third class of size one in 1,982 cases, size two in 86 cases and size three in one case. Every recorded graph uses exactly c colors. The checker examines its actual edge colors, attachment colors and every class-prefix palette. Vertices in each class are interchangeable up to relabeling private colors, so these prefixes cover the induced palette counts of every subset. Across the target–total witnesses the checks account for 2,075,088,992 finite edges and 525,253,485 prefix palettes. Identical graphs used for several targets are painted once and tested against all the corresponding forbidden sizes.

The [certificate](balanced-range-1564-certificate.json) gives the profiles and all nonzero third-class witnesses. The two-class rows are reconstructed in the fixed enumeration order. The verifier checks exact equality between the required totals and the witness list for each target, including the per-target witness and obligation digests. The ordered results have SHA-256 `845ab5e125614abe0e2ff22da8b984664cca15cedc6d7f8794f3524396913067`. To reproduce the [per-target results](balanced-range-1564-report.json), run `node alteration-targets.mjs balanced-range-1564-certificate.json`. The verifier also reproduces the existing six- and seven-target certificates and their original digests. Native Lean formalization is pending.

The [coverage index](../symbolic-coverage.json) records the exact scope of the explicit roster and the separate credit for earlier symbolic families. The four-set coloring method and its provenance are described in the linked construction proofs.
