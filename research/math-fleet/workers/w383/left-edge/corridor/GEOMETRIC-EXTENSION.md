# Single-seed 51-percent window through time 4302010689

For every single-color center run of length n beginning at a ≥ 4 in the singleton Rule 30 evolution, the joined finite verification and the kernel-checked marker geometry give
```
n + min(ceil(49*a/100), 2107985238) ≤ a.
```
Consequently 100n ≤ 51a at every start from 4 through 4302010689. For all a ≥ 4225489049 the permanent white and black savings are at least 2107985238 and 2107985243 respectively.

This extends the previous 250000000-column geometric certificate, including its directly verified short starting interval. Beginning with that certificate's final word pair and markers, the new scan checks every recurrence to the first zero driver at offset 1420878968. It obtains a common white saving 1420878953 and black saving 1420878955 for all ages starting at 2848126829. Since the preceding word has even parity, the true singleton's next temporal phase is one of two complementary words from that same age, regardless of its transient. Both are checked. They give the following terminal data at the common offset 2107985254.

| Word at the first branch | Guaranteed settled age | White saving | Black saving |
| --- | ---: | ---: | ---: |
| 892783578 | 4225489049 | 2107985238 | 2107985243 |
| 3402183717 | 4225452692 | 2107985241 | 2107985246 |

Every intermediate age is covered by exactly the criterion in GEOMETRIC-RUN.md, comparing 100 times the *previous* all-phase marker with 49 times the next settlement time. Both child scans use only the conservative common saving 1420877969 from the shared checkpoint. Taking the smaller of the two terminal savings and the larger of the settlement times is valid without choosing the singleton's unknown phase. Once a branch has reached its own final checkpoint, its permanent saving continues at all later ages.

To reproduce the calculation, run geometric-run.mjs for the earlier segment and geometric-extension.mjs for the common trunk and both alternative phases. The numerical traversals use exact arithmetic on 32-bit words and exact integer comparisons throughout. The optional displayed minimum percentage uses floating point only as a diagnostic. Every offset, marker, age, and product in the proofs lies below 2^53, and the signed bitwise operations are confined to the 32-bit temporal words. The full multi-billion-step calculation has no numerical Lean receipt. The generic marker implications have their own previously accepted receipts. Wolfram's prior lower bound on the 64-period diagonal is cited in FINITE-SEED-SENSITIVITY.md. The proportional estimate has the finite range displayed here.
