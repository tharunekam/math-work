# The prescribed fourteen-term prefix through ranks 23 and 24

Fix the increasing initial row `[0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566]`. Among its increasing B₃ extensions of terminal rank `n`, minimize `max(a_i/i^3)` over the one-based ranks of the row. Direct exhaustive enumeration gives the following sharp ratios and unique minimizing continuations.

| Terminal rank | Minimum finite ratio | Rank of equality | Continuation |
| ---: | ---: | ---: | --- |
| 23 | 15325/12167 | 23 | 3330, 4823, 5938, 6570, 8562, 9804, 10986, 13198, 15325 |
| 24 | 18107/13824 | 24 | 2704, 3946, 5679, 6880, 8854, 9926, 11718, 13374, 15590, 18107 |

At rank 23 the strict cubic caps at successive ranks 15–23 are `[4250, 5159, 6188, 7345, 8639, 10076, 11664, 13411, 15324]`. Exact enumeration extends `[521, 14666, 107593, 272089, 257142, 79054, 7682, 215, 0]` rows at the successive ranks. Changing the last cap to 15325 produces exactly one terminal row.

At rank 24 the strict caps at ranks 15–24 are `[4420, 5365, 6435, 7638, 8984, 10478, 12130, 13947, 15936, 18106]`. Exact enumeration extends `[659, 27114, 296021, 1178403, 1915412, 1055382, 204159, 11986, 215, 0]` rows. Changing the last cap to 18107 produces exactly one terminal row.

For each candidate `x>max(A)`, the search rejects both types of collision `x+a+b=c+d+e` and `2x+a=c+d+e` among old terms. If the old row is B₃, these give a complete test. Indeed, cancelling copies of `x` from both sides of a collision and padding the shorter equal lengths by the same old term produces one of these two forms, while three copies of `x` exceed every old triple. A direct independent check of the positive witnesses counts 2300 and 2600 unordered triples with repetition, respectively.

At rank 23 a smaller one-copy search also certifies infeasibility after inspecting the two-copy rule at `6074, 5190, 9129` only. Without these inspections three spurious leaves survive. Each uses an adjacent pair `(y,x)` with `x=y+510` and `2x+546=1566+2y`. These numerical searches describe one fixed prefix and finite ranks.

At rank 24 six strict one-copy terminal rows survive. A full rerun applying the two-copy test only at `8636, 7912, 5614, 6430, 3962, 3991` ends with zero terminal rows and has counts `[659, 27805, 335571, 1521477, 2849015, 1796122, 409398, 28476, 578, 0]`. Five of the six special entries use the same gap of 510. The sixth uses `2*8636=4784+5359+7129`.

The Lean kernel has verified both positive witnesses. The two universal lower bounds and uniqueness claims here were checked by exact integer enumeration. Run `node rooted_14_frontiers_20_22.mjs rooted_14_frontiers_23_24.json` to reproduce the exact strict and inclusive trees, both relaxed strict trees, and the positive triple checks. See `receipts/rooted23-to24-upper-local.txt` for the formal witnesses.
