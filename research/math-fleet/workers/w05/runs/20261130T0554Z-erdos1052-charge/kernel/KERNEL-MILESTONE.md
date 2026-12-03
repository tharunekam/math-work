# Erdős 1052 H2 kernel milestone

Lean checked a 128-row subtree of the proposed finite H2 certificate. The selected strict traversal with hybrid data and trial divisors checked in 16.1 seconds. The entire invocation took 55.482 seconds and peaked at 6,460,816 KiB. The subtree starts at depth 36 with b = 69,247, D = 2,361,183,241,434,822,606,848 and factors {43, 61, 79, 127, 13,183, 16,381, 69,247}. Its cursor advanced from 390,662 to 397,577.

The selected assembly is 383,097 bytes with SHA-256 `685e83c310087e7f09a5db2dd011eab245c9d00af3edb25bc9f26e2af9ffdda5`. Both its cursor result and its mathematical support theorem report only `propext`, `Classical.choice`, and `Quot.sound`. The log SHA-256 is `8d6b9bb3ae7ceb43c2138b04ce7ec293ba1a5522a5af039128271282cfdd2dca`.

| Matched 128-row kernel run | Proof seconds | Total seconds | Peak KiB |
| --- | ---: | ---: | ---: |
| hybrid | 30.3 | 63.682 | 6,424,472 |
| monolithic | 20.3 | 87.104 | 6,609,136 |
| hybrid-strict-trial | 16.1 | 55.482 | 6,460,816 |
| monolithic-strict-trial | 15.4 | 73.510 | 6,324,332 |
| hybrid-strict-gcd | 17.5 | 44.113 | 6,350,104 |
| hybrid-strict-gcd-args | 20.9 | 48.880 | 6,455,560 |

All six runs exited 0 on the same typed state. The strict variant proves that rebuilding the subset product, total charge and first exponent preserves the original scans. Lean’s kernel accelerates `Nat.gcd`. These timings support comparisons between the sampled variants; a separate causal claim about any one operation requires a matched measurement.

The calibration imports Mathlib and contains the exact upstream H2 definition, SHA-256 `680c94e596ac8a61de6e04b46a1d9b0d26321e552527439684d02b2fd4879438`. The independent audit checked the packed data and proper-divisor evidence. The full native witness has 20,960 charged rows and 7,111 original direct states.

**Still pending** is a kernel verdict for the complete depth-46 root at cursor 0 through 978,910, using the actual catalog import and the unchanged official checker. No official acceptance, upstream PR, merge, or credit is recorded for this work.

`KERNEL-MILESTONE-REVIEW.json` pins every comparison source and log, the source components, and each printed axiom list. The selected self-contained assembly and its log suffice for the checkpoint; the historical comparisons are identified there by SHA-256.
