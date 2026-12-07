# Bitmap coverage of the 901-entry prime table

`StrideSieve.lean` preserves the generic `stride`, `crossed`, and `mask` definitions and their proofs from W9061575, whose verified source is `research/math-fleet/workers/w9061575/byte-sieve/BitSieve.lean` at commit `c5c332ad70ee6864059cfca3a80233077320c13c`. The W75-specific bound and final primality theorem have been omitted. W9061584 supplies the 23 finite rows and the separate proof of membership in the registered table.

`BitmapTable.lean` derives one bit for each table position, checks 64 blocks of 14 or 15 indices, and joins them with bitwise OR. The 23 W75 stride masks use 197 total doublings, with the first multiple at twice the divisor. The union with the two low bits is exactly full through bit 7001, which was independently checked with integer arithmetic.

To test, copy both files beside W9061584/Evaluator.lean and compile W9061584.StrideSieve followed by W9061584.BitmapTable. It exports `bitmap_contains` with the same existential index conclusion as the accepted factorial certificate, directly from prime membership. This independent route has no dependency on the factorial backend. The source awaits its own native kernel receipt.
