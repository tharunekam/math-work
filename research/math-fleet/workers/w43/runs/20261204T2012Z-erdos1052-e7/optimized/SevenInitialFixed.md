# Verified fixed-anchor initial configurations

Lean 4.33.1 checked `SevenFixed.initial1`, `initial2`, and `initial3`. Each recursive audit reports exactly `propext`, `Classical.choice`, and `Quot.sound`. The successful run exited zero in 734.568 seconds with peak RSS 4,119,000 KiB. Source SHA256 `4f94e1d8cc819349bb7d99ce09aa34349e0615b442e240dbc82a6b0d8251b454` and receipt SHA256 `d7a207722e66f78b42efe8063d8210d80801fc5e2801f75e7f0961155ad3a3f3` identify the verified files.

Write `m` for the binary valuation. Given a unitary-perfect integer with 3 as its sole repeated odd prime, exponent seven at 3, and `m ≥ 256`, the three theorems construct these search configurations.

| Condition on m | Anchor | Forced prefix |
| --- | ---: | --- |
| `m % 4 = 2` | 5 | `[5,23,137,547]` |
| `m % 8 = 4` | 17 | `[17,23,137,547]` |
| `m % 16 = 8` | 257 | `[11,43,257,23,137,547]` |

The accepted kernel balance gives the common forced primes. The three residue conditions force the anchors because the matched Fermat factor divides `2^m+1`. In the last case, prime closure forces 43 from 257 and 11 from 43. Each theorem establishes the corresponding `SevenFixed.Ctx` and `St` assumptions with 3 excluded from the simple-prime set. The independently checked arithmetic in `SevenInitialBudget` supplies the successor-product budget.

The earlier interrupted run has its own record in `SevenInitialFixed.interrupted.json`. The completed receipt records the subsequent successful build and all three axiom audits. The exact target requires the corresponding concrete search-certificate checks.
