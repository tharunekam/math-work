# Exact record lags through spatial period 2^29

For every even integer P and every cutoff R less than the first lag that breaks P-periodicity, the first R+1 bits of the westward reconstruction at site −P coincide with those at zero. Conversely, if the previous diagonals have period dividing P, the P-shift along their successor has one fixed XOR difference, so it suffices to compare the successor bits at −P and 0. Inducting over lag, the first nonzero bit in M_P XOR 1 is precisely the first lag that breaks P. For P=2^v this is the period-doubling record r_v.

The 96-bit unsigned recurrence in check-deep-records.mjs computed the following values at v=1,…,29:
```
1, 2, 4, 5, 7, 10, 11, 13, 16, 17, 19, 23, 24, 29, 31, 32, 36, 37, 39, 42, 44, 45, 47, 51, 53, 54, 57, 61, 63
```
The last records are r_27=57, r_28=61 and r_29=63. The final westward word modulo 2^96 is 0x318d55f68000000000000001. At each step only XOR, AND, NOT and left shifts appear, so reduction modulo 2^96 commutes with the recurrence. The lowest disagreement is exactly determined whenever the output is nonzero. All 29 checkpoints were nonzero. This computation made 536,870,912 exact westward updates. The separate positive-diagonal algorithm agrees on the first 18 records, and its literal truth-table cross-check covers 22,800 observations. The calculation to v=29 is finite numerical evidence.

For each even site j with 2-adic valuation v, the first two changed times are j and j+r_v in the autonomous two-patch presentation. In the one-patch coordinates they are k and k+r_v at k=j−4, after dropping the first four ticks. These data apply to arbitrarily distant sites in each of the 29 congruence classes. They do not require extrapolating the displayed sequence. The asymptotic spatial density among even sites of each class is 2^{-v}, so those classes together describe all but a fraction 2^{-29} of the even sites.
