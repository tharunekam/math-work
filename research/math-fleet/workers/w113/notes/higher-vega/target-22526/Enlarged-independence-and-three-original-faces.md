# Enlarged independence range and three original faces of mask 22526

Every normalized weighting of the original twelve-site support 22526 with maximum independent mass at most 381/1000 admits a half of unordered energy at most 1/50. The previously solved price representatives handle all owners other than the outstanding 668 cases. For each of the outstanding flags the following original rational certificate proves a strict upper bound. Reflection transports flag 2 to flag 32.

| Original flag | Independent-mass cap | Physical generators | Half rules | Exact mixed controls | Maximum unordered control |
|---|---:|---:|---:|---:|---:|
| 2 or 32 | 381/1000 | 3,455 | 25 | 5,970,240 | 4,995,862,857 / 250,000,000,000 |
| 34 | 193/500 | 4,262 | 20 | 9,084,453 | 19,979,504,031 / 1,000,000,000,000 |

The verifier reconstructs the weight cone cut from its complete original ray table. For each policy it fills the capacity according to two prescribed physical vertex orders and selects the alternate half where its self energy improves by the specified threshold. Every resulting half has mass exactly one half and fits every capacity coordinate. The integer policy weights define a common lottery over all generators. For a convex combination of capacities, the same convex combination of selected halves is an admissible half under each policy. Bilinear expansion bounds its expected energy by the largest mixed control. The verifier compares the full rational controls by cross-multiplication with Python integers and records actual attaining generator pairs. The physical support outside the displayed independence ranges has remaining open cases.

The published variation estimate in `Transfer-beyond-the-verified-cap.md` also gives strict bounds on the slightly larger closed intervals through 3,095,529,845,711 / 8,124,731,085,705 for flag 2 and 8,684,672,064,496 / 22,499,077,681,395 for flag 34. It interpolates to a minimum-independence generator and spends less than the displayed strict margin.

Run `python verify_enlarged_independence.py` to reproduce `enlarged-independence-replay.json` from the two lotteries and the SHA-pinned original inputs.

## Three additional original faces

The three source cones below were open in the frozen 7bdd147a688de8a948e072a261f39acab8f28dd1 frontier. Their entire real weight cones now satisfy the sparse-half bound, and equality holds precisely at balanced complete pentagon blow-ups.

| Original parent and face route | Thick-pentagon leaves | Numeric portfolios, including exposed-face certificates | Verified mixed controls |
|---|---:|---:|---:|
| 2 / 44 / 6 / 1 / 46 / 35 | 2 | 4 | 9,204 |
| 2 / 44 / 6 / 1 / 46 / 43 | 2 | 8 | 36,523 |
| 2 / 45 / 54 / 32 / 34 | 2 | 6 | 13,091 |

For face 43 there are two exceptional boundaries at the physical class floor 19/115. One is covered by a union of already strict numerical regions. On the other, a further 94-generator component carries its own physical half lottery. Its only generator whose diagonal control can equal 1/50 is proportional, in the original twelve-coordinate order, to (0,0,0,23,0,0,4,0,19,23,23,23). Its independence mass equals 2/5. If a convex combination includes any other generator with positive coefficient, the diagonal term makes the total strictly smaller. The earlier original threshold classification then gives the full equality criterion, including the exceptional point. The other two faces use strict numeric selectors and independently authenticated thick pentagon leaves.

Each physical patch is recovered against its signed original path in the archived source. For example, run `node replay-thick-siblings.mjs 2-44-6-1-46-43 more-thick-price-manifest.json`. The same entry point accepts either of the other two dash-delimited paths. The original seven-checkpoint implementation remains available at fe6c751983ec831fd75215e76c728ca144047805.
