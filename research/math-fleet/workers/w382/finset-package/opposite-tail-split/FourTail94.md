# A 13,812-candidate certificate for 94 sites

The largest four-term-progression-free subset of the 94-site interval has 42 points. Fausto A. C. Cariboni's table already covers the numerical value through 142 sites. The independent certificate here uses the complete 90-site labelled extremizer catalogue at 41c39fdf1038fbe43b2553efb26be5ccde741035. [OEIS A003003](https://oeis.org/A003003)

The four consecutive final sites contain at most three chosen points. A 43-set on 94 would therefore have 40 points in the first 90, which is the proved cap, and exactly three points on the last four sites. There are 3,453 options for the first word and four options for the missing final site. Every one of these 13,812 boards has a four-term progression. The existing 42-point witness on 93 supplies the matching lower bound.

Each entry in `four-tail94.json` encodes the step and zero-based start as 94 times the step plus the start. The four entries in each row correspond to missing 90, 91, 92, 93, in order. The rows follow the ordered masks in `catalogue40.json`. Positive steps range from 1 to 15. Two independent computations, a direct test of all possible terminal physical progressions and a full bit-mask test on each candidate board, gave the same smallest step for every candidate. Run `node verify-four-tail94.cjs` to check the four literal locations of every witness.

The new 93-site six-boundary program is also preserved here. Its first full traversal comprised 304 rows, 102,736,016 left/middle assignments, 207,474,587 near nodes and 144,081 residual states; every residual was excluded by the capacity/deletion check. A second traversal will supply the per-row ledger after a runtime reset. The direct 94-site result above only uses the already published full 90-site catalogue.
