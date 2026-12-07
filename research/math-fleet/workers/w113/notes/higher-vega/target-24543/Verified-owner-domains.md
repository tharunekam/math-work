# Whole maximum-independent-set domains for physical support 24543

Put nonnegative weights of total one on the original Vega16 vertices in support 24543. If at least one row below is a maximum-weight independent set, there is a vector bounded by the vertex weights, of total mass one half, whose unordered edge energy is at most 1/50. The statement includes zero capacities and ties for maximum independent mass.

The vertex labels in the table are the original Vega16 labels. The owner mask uses the thirteen retained vertices in increasing order.

| Owner mask | Original vertices of a maximum independent set | Exceptional roots | Verified charts | Corner-pair inequalities |
| ---: | --- | ---: | ---: | ---: |
| [526](owners/owner-526.json) | 1, 2, 3, 10 | 0–5 | 13 | 1,820,097 |
| [540](owners/owner-540.json) | 2, 3, 4, 10 | 6–11 | 27 | 2,720,961 |
| [1176](owners/owner-1176.json) | 3, 4, 8, 11 | 21–26 | 6 | 3,523,587 |
| [1200](owners/owner-1200.json) | 4, 6, 8, 11 | 27–42 | 72 | 7,236,888 |
| [1248](owners/owner-1248.json) | 6, 7, 8, 11 | 43–48 | 16 | 1,891,350 |
| [2311](owners/owner-2311.json) | 0, 1, 2, 9, 12 | 65–70 | 19 | 2,692,086 |
| [2371](owners/owner-2371.json) | 0, 1, 7, 9, 12 | 71–84 | 14 | 3,629,316 |
| [2401](owners/owner-2401.json) | 0, 6, 7, 9, 12 | 85–100 | 16 | 2,936,616 |
| [2688](certified-price-cores.json) | 8, 10, 12 | 113–115 | 28 | 1,928,341 |
| [4359](owners/owner-4359.json) | 0, 1, 2, 9, 14 | 150–170 | 125 | 10,593,784 |
| [4419](owners/owner-4419.json) | 0, 1, 7, 9, 14 | 171–185 | 15 | 3,567,426 |
| [4449](owners/owner-4449.json) | 0, 6, 7, 9, 14 | 186–196 | 11 | 4,486,238 |
| [5144](owners/owner-5144.json) | 3, 4, 11, 14 | 197–207 | 161 | 10,743,644 |
| [5168](owners/owner-5168.json) | 4, 6, 11, 14 | 208–220 | 13 | 2,465,948 |

The 14 complete ownership domains account for 150 of the 238 exceptional roots. Their 536 charts have 197,187 corner occurrences and 60,236,282 distinct within-chart corner-pair checks counted with multiplicity across charts.

For maximum independent mass below 2/5, the original price forest covers each signed comparison except its listed exceptional roots. Each indicated root is certified on its full closed cone. In the forest’s strict generic part, a row outside the exceptional signs already gives a sparse half. For maximum independent mass at least 2/5 the independent-set bound applies. Any tied maximum can be approximated by uniquely favoring the listed maximal independent set with a small positive perturbation supported on its sites, followed by a smaller generic perturbation. The normalized weights converge to the original weights, and compactness gives a limiting feasible half.

In each exceptional chart the recorded policy supplies a half at every physical corner. Convex interpolation within the chart preserves the box constraints and total mass. Expanding the weighted average of policy energies gives the recorded polarized corner-pair inequalities. At least one of the positive-weight policies therefore attains the bound at the requested capacity. Each geometric pull covers its complete list of opposite facets.

Run the original decision forest verifier and then the indicated owner verifier from this directory. Owner 2688 uses its earlier standalone checker.

```sh
node ../capacity-price-cones/generate-price-forest.mjs verify price-forest.json
node verify_certified_price_cores.mjs
node verify-w113-owner.mjs 526
node verify-w113-owner.mjs 540
node verify-w113-owner.mjs 1176
node verify-w113-owner.mjs 1200
node verify-w113-owner.mjs 1248
node verify-w113-owner.mjs 2311
node verify-w113-owner.mjs 2371
node verify-w113-owner.mjs 2401
node verify-w113-owner.mjs 4359
node verify-w113-owner.mjs 4419
node verify-w113-owner.mjs 4449
node verify-w113-owner.mjs 5144
node verify-w113-owner.mjs 5168
```
