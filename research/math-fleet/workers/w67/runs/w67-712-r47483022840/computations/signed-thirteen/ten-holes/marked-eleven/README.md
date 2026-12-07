# Complete eleven-point E99/H6 catalogue under the H10 signed-degree mark

On an eleven-point restriction let r(v) denote ordinary degree minus incident holes. The mark is the existence of integers s(v)≥0 summing to 2 and weights w(v) equal to +1 seven times, 0 three times, and −1 once, with r(v)=25−s(v)+w(v). This is necessary after deleting the incidence-profile light/heavy pair in the thirteen-point H10 equality case. We do not mark particular names in the retained canonical rows.

## Parent coverage

Delete the unique w=−1 vertex. Its signed degree is at most 24 and at least 22; it deletes E99−H6=93 to a ten-point score of at least 69. The established ten-point coefficient caps leave E72/H3, E73/H4, E74/H4, E75/H6. The complete rosters are in the sibling unrestricted pair-coverage packet `1d0e149492fe6fe1f41b473f65a23620db4e583a`, and are repeated here by the identical raw Git blob IDs.

The primary search enumerates every permitted existing row assignment at each parent, including empty and singleton rows. Across each old assignment it enumerates disjoint incoming and outgoing sets at the restored vertex and selects exactly the required number of new holes. It rejects every old ordinary triangle fully restored in the link, checks the signed-degree mark, and canonicalizes the resulting pair of row and hole families. The alternate algorithm first enumerates the admissible signed-degree/incident-hole count vectors and builds the new hole graph with exactly those degrees. Their native sources are preserved. Complete primary coverage suffices for the catalogue. Alternate full-cohort agreement is not required for this record.

| Ten-point deletion | Parent types | Parent directions | Fork-count-compatible restorations | Valid labels | Directed types |
| --- | ---: | ---: | ---: | ---: | ---: |
| E72/H3 | 1454 | 3989 | 11,432,474 | 12,666 | 2,287 |
| E73/H4 | 1137 | 14264 | 73,141,006 | 13,350 | 2,563 |
| E74/H4 | 186 | 1022 | 3,382,820 | 1,731 | 534 |
| E75/H6 | 20 | 1787 | 4,299,522 | 0 | 0 |

The four strata have 3,231 distinct unmarked-isomorphism directed types in union. The minimum ordinary pair degree is 1 on 47, 2 on 1,746, 3 on 1,406, and 4 on 32 types. Thus no marked E99/H6 can retain a pair of ordinary degree zero. In the application the exceptional pair is retained and has degree zero.

Run `node verify.js` for a direct witness, mark, canonical deduplication, tetrahedron, and minimum-codegree check. Each input row is a decimal destination bitmask; each hole is a three-element bit mask. Run `node verify.js --enumerate` to reproduce all four primary lifts, or `node verify.js --alternate` for the alternate degree-first construction.
