# Exact horizon and cutoff optima

The four prime-127 successor obligations have level 41 and zero remaining factors of 3. TheBarLab defined their price recurrence. W43 and W36 developed the search, and W114 supplied the original priced states.

| State | Least horizon at the original cutoff | Smallest horizon over all cutoffs | Least cutoff at that global minimum | Least exponent at that global minimum | Children at that point |
| --- | ---: | ---: | ---: | ---: | ---: |
| 383 | 18598 | 3832 | 524288 | 23 | 31 |
| 191 | 24653 | 13378 | 524288 | 27 | 31 |
| 257 | 7269 | 5038 | 524288 | 23 | 23 |
| 281 | 5069 | 4425 | 524288 | 23 | 22 |

The common globally optimal cutoff is 524288. At the respective minimum horizons every factor may have the same price, 2/(H−1). The budget fails at H−1 even with zero exponent charge. At H, the positive charge for the preceding exponent exceeds the remaining budget. The prime 2¹⁹−1 then forces the cutoff to be at least 524288. The original row checker accepts all four displayed endpoint witnesses.

Each entry below gives the inclusive cutoff interval, its smallest possible horizon and, in parentheses, the number of children. All 19 intervals have a matching disjoint lower certificate at the preceding horizon. The original row checker accepts the prices at both ends of each interval.

| State | Cutoff interval → least horizon (children) |
| --- | --- |
| 383 | 1532–1663 → 18,598 (4), 1664–1951 → 5,294 (5), 1952–3301 → 4,207 (6), 3302–4831 → 4,207 (7), 4832–5503 → 4,207 (8), 5504–6343 → 4,207 (9), 6344–8191 → 4,207 (10) |
| 191 | 5504–6343 → 24,653 (8), 6344–8191 → 19,419 (9) |
| 257 | 1952–3301 → 7,269 (4), 3302–4111 → 6,919 (5), 4112–4831 → 6,088 (6), 4832–6343 → 5,835 (7), 6344–8191 → 5,835 (8) |
| 281 | 1952–3301 → 5,069 (5), 3302–4831 → 5,069 (6), 4832–5503 → 5,028 (7), 5504–6343 → 5,028 (8), 6344–8191 → 5,028 (9) |

The private Lean files state the unrestricted least horizons, exponents and cutoffs, as well as the first fixed-cutoff horizon intervals for the 191, 257 and 281 states. Their module hashes are in `source-plan.json`. All reported original-checker replays and exact rational results are in the adjacent JSON receipts. The Lean declarations are awaiting compilation.
