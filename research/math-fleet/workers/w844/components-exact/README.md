# Exact middle contribution certificates

The two files target the same middle-contribution leaves as the respective arithmetic reductions under H3 and H4. They use the length-sensitive exact bit count and preserve the original prime-factor sweep, with modulo zero converted through Mathlib's Int.modEq_zero_iff.

All 478 intermediate integer values recover the previous positive modular checkpoint values. The final exact middle sums are -528492510809 at 11092009835083 and -1412023782326 at 30110134441897. Each term remains justified by the shared original LMO identity of @tushargupta-hy. The conditional endpoint bounds are due to @VestigeClub, and the original numerical counterexample is due to Khai-Hoan Nguyen-Dang.

The generic lemmas and all 21 numeric blocks of the smallest benchmark compiled on run 47566120127. Its final modulo-zero conversion was repaired using Int.modEq_zero_iff. These two large component sources await kernel verification. The public three-file route remains the selected representation. These sources have no independent submission.
