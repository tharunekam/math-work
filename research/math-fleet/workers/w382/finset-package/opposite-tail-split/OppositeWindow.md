# Opposite capacity for all 2,892 catalogue words

For each 23-point word in the published W382 catalogue, every compatible opposite half on 90 sites has at most 17 points. This verifies the exact hypothesis R2.H3.R1.H2. Combined with the catalogue coverage hypothesis R2.H3.R1.H1, the existing parent theorem gives a total of at most 40 whenever the larger half has size 23. The original Lean sources remain in their two separate stock checks. [Parent catalogue and implication](https://github.com/tharunekam/math-work/commit/72e5412434e5918d8290e3f7976a9788a90cfd25) · [Original coverage check](https://github.com/tharunekam/math-work/actions/runs/47831658902) · [Earlier opposite-capacity candidate](https://github.com/tharunekam/math-work/commit/fdad48fd45ec96469b7077bfa0f74728dc137513) · [Its original stock check](https://github.com/tharunekam/math-work/actions/runs/47811156509)

The earlier W382 128-page kernel proof had already established the same 90-site bound for first-half population 23. Its completed audit reported 259 axiom checks. This article supplies an independent capacity recurrence and a small residual certificate for the specific catalogue hypothesis. [Earlier 23-point source](https://github.com/tharunekam/math-work/commit/5e8686849271c59f14a67ee72b024ed223967b63) · [Completed research kernel run](https://github.com/tharunekam/math-work/actions/runs/47761764971)

Number the physical sites from 0 through 89. Fix the first 45 sites to a parent word. Divide the opposite half into 22 near sites, 45 through 66, and 23 far sites, 67 through 89. For each physical four-term progression, discard it if a required fixed site is absent. Otherwise its remaining near and far sites give a forbidden set. A progression entirely inside the fixed half cannot occur because the word is free.

For each available far mask M, let C(M) be the maximum size of a four-term-progression-free subset of M. If M is free, C(M) is its population. Otherwise choose a progression A inside M. Every free subset omits a site of A, so C(M) is the maximum of C(M minus one site of A) over its four sites. The evaluator computes all 8,388,608 capacities in increasing mask order. A second evaluator independently enumerates free far words and propagates their cardinalities to supersets. The two values agree at every mask, including the full mask whose capacity is 14.

Unary clauses first remove individual near sites. Enumerate the remaining near subsets E. A clause with zero far sites rejects E if its near sites are present. A clause with exactly one far site then forbids that site whenever its near sites are present. With M the complement of these forbidden far sites, the total opposite population is at most |E|+C(M). Clauses with two or three far sites can only reduce this bound.

| Largest bound over eligible near choices for one fixed word | Fixed words |
|---:|---:|
| 14 | 39 |
| 15 | 660 |
| 16 | 1,376 |
| 17 | 716 |
| 18 | 94 |
| 19 | 7 |

Of 300,227 near subsets, 176,509 survive the zero-far clauses. The capacity bound excludes an opposite 18 for 176,144 of those. The remaining 365 choices belong to 101 fixed words. For each remaining choice, keep every two- or three-site far clause whose near condition holds. If such a clause U lies inside M, every valid far subset belongs to one of the cases obtained by deleting a single site of U. Repeat until C(M) is below the needed far population. All 365 trees close in a total of 1,216 nodes, with maximum depth 4 and maximum tree size 9.

An independent final comparison enumerates every free far word of the required cardinality contained in each surviving far mask. It reconstructs each full 90-site board and checks all physical common differences. Every one of the 1,304 boards has a four-term progression. If an opposite half had at least 18 points, taking exactly 18 of them would preserve freeness and would have appeared in the calculation.

Run `node verify-23.cjs` in this directory to reproduce both capacity tables, both residual checks, and every value in `capacity-23.json`. These finite comparisons supply a reproducible mathematical verification. The linked stock runs determine the Lean verdicts.
