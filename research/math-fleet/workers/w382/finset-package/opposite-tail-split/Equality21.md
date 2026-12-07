# All 21-plus-19 extremizers and the unique reflection-fixed board

Exactly 890 four-term-progression-free 40-point boards on 90 labelled sites have 21 points in positions 1 through 45 and 19 in positions 46 through 90. Nine have span 88, 99 have span 89 and 782 have span 90. The complete decimal masks take position 1 as the least-significant bit. Translation to a different set of physical sites counts separately.

| Even sites in the left half | Odd sites | Free left words | 40-point boards |
|---:|---:|---:|---:|
| 8 | 13 | 57,272 | 0 |
| 9 | 12 | 713,163 | 43 |
| 10 | 11 | 2,470,212 | 235 |
| 11 | 10 | 3,209,141 | 315 |
| 12 | 9 | 1,587,602 | 260 |
| 13 | 8 | 238,544 | 36 |
| 14 | 7 | 5,574 | 1 |

All 8,281,508 left masks occur in the same 128 disjoint pieces as the verified 21-point upper bound. The generator retains actual boards by reopening a live near and far state and checking its remaining far subsets in the full 90-site interval. Every returned board has its requested half populations and passes the physical progression test at every difference. [Upper bound and earlier W382 priority](Population21.md)

Together with the 247 ordered 22+18 boards, 17 ordered 23+17 boards and zero 24+16 boards, the catalogue gives exactly 1,154 reflection pairs and 2,308 labelled boards with unequal half populations. Reflection about the midpoint exchanges the two half populations, so the two orientations are disjoint. [Other unequal-population catalogues](Equality22Through24.md)

## Pruning with a second 45-site search

On a 45-site opposite half, split into the first 22 near sites and the last 23 far sites. For each target population and each possible internally free near mask N, a packed search lists the far completions of the prescribed complementary population. Every physical progression crossing this split excludes its far columns as soon as its near sites are present. The far columns are grouped by their selection at local far indices 0, 3, 7 and 12. Record the 16 possible sets of allowed distinguished sites under which at least one far completion survives. A larger allowed set retains every prior completion.

For cut k, form a union of these rows over all near submasks of an available mask that agree on the lowest k bits. Compute the unions by the subset recurrence over near indices at least k. In a search state let S be the selected near sites, Q the undecided near sites and F the permitted far sites. Take the largest cut among 0, 6, 12, 18 and 22 that lies at or below the smallest undecided near index. When Q is empty use 22. Every completion then occurs in the row of S∪Q restricted in this way. If that row cannot use the distinguished far sites remaining in F, the state is impossible. The existing upper bound from the near and far capacities still applies. The full table for target 19 contains 609,448 exact nonempty near rows. Run `node verify-equality-21.cjs` to reconstruct the tables, all 128 half-word ranges and their exact output masks.

## Reflection-fixed balanced boards

Folding position i onto position 89−i on the zero-based 90-site interval leaves 45 two-site orbits. A reflection-fixed 40-point board chooses exactly 20 orbits. Projecting the 1,305 physical four-term progressions onto these orbits gives 654 distinct forbidden sets. Split the orbits by parity, enumerate their two free parity words, and filter the opposite columns by every forbidden set whose fixed-side requirements are met. This includes constraints where different physical sites in one progression belong to the same orbit.

Exactly one symmetric board survives. Its decimal mask is **1144912180865504706700821303**. Its 20 chosen orbits have 12 even and eight odd zero-based orbit indices. Run `node verify-reflection-fixed.cjs` to reconstruct the folded table and the full physical board. The remaining 20+20 boards occur in distinct reflection pairs. Their complete enumeration is in progress.
