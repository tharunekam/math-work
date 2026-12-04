# Exponent-seven sharp-bound research

This is a credited adaptation of @nocluetoday PR #52334, immutable head `437342f54bc5f1b4e2771b7175215298c7bbe742`, whose source itself credits the ancestor reductions and PRs #42246/#43638. The exponent-five target is not claimed or modified.

`SevenHigh.lean` adapts the generic path bound, per-root candidate cutoff, and certificate soundness framework to coefficients 2188/2187, 3-capacity seven, and seed prime 547. It omits initial-configuration and final target proofs and concrete certificates. **It is not yet compiled or verified.** The standalone arithmetic hints module `SevenArith.lean` compiled with exact Lean 4.33.1, warningAsError, one thread, and 2048 MiB. Hint values cannot prove primality or compositeness by assertion: the checker validates every proper-divisor witness.

`sharp_probe.py` is a bounded exact-integer prototype of those checker operations. The initial 1,000-node high-case run closed 979 visited nodes in about 2.46 seconds, stopping at the explicit node cap. This does not imply completion or a global complexity bound. The final proof must be checked in Lean; Python results carry no proof authority.

The larger search is capped separately. Final upstream lint permits only the exact required reduction import plus Mathlib imports and defaults to a 512 KiB proof file. Any development imports must be inlined or replaced with accepted transitive dependencies. No limit is bypassed.
