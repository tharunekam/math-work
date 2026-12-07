# Exact maxima of old-chord coincidences at fourteen polygon orders

At each listed order m let z be any primitive complex mth root. A single observer of the form p = 1+z^a−z^b has nonzero norm unequal to one and realizes the maximum number of polygon sites visible at old positive polygon chord lengths. Repeated chord lengths are counted at their different sites. The companion upper bounds use the independent field enumeration in [exact-internal-hits](../exact-internal-hits/internal-hits.md).

| m | a | b | sites at old chord lengths |
|---:|---:|---:|---:|
| 7 | 1 | 2 | 2 |
| 8 | 1 | 2 | 3 |
| 9 | 3 | 1 | 4 |
| 10 | 1 | 2 | 3 |
| 12 | 1 | 2 | 6 |
| 13 | 1 | 2 | 2 |
| 14 | 1 | 2 | 4 |
| 15 | 5 | 1 | 4 |
| 16 | 1 | 2 | 3 |
| 18 | 1 | 3 | 6 |
| 20 | 4 | 2 | 5 |
| 22 | 1 | 2 | 3 |
| 24 | 1 | 5 | 8 |
| 30 | 1 | 5 | 9 |

The model manifest lists every contributing site exponent and a matching old chord for it. The search in verify.mjs checks every pair a,b in the cyclic group, represents coordinates exactly in the integral cyclotomic quotient, and discards the center and all norm-one observers. The lower-bound proof requires only the displayed winners. The independent source generator checks each algebraic equality by ordinary integer polynomial division and produces a stock Lean proof for the actual Euclidean distances. It derives the cyclotomic modulus relation by a displayed exact polynomial identity and the primitive root's return order. Explicit integer multiples for both nonzero coordinates and nonunit norm use the product of all nonidentity cyclotomic conjugates. These lower-bound modules require Mathlib and their own two-dimensional distance bridge, independently of the modular upper-bound transfer.

For example, for the regular 30-gon the nine site exponents are 0,1,4,6,20,22,25,26,28. Spokes from p=1+z−z^5 there are respectively the internal chords of exponents 4,5,9,14,14,9,5,4,3. Its exact maximum is nine. At orders 7 and 13 the two-site witness p=1+z−z² also follows directly from comparing its spokes at 1 and z to chords; its squared norm is 3−z²−z^(−2), strictly larger than one. For the other orders all asserted extra coincidences are present in the emitted polynomial identities.

A source hash or ordinary arithmetic replay is not a native checker verdict. The grader retains source, command, stdout, exit status and approved-axiom reports for each grade.
