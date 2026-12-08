# The 27t² refinement

When n differs from 1 modulo 3, all nine second-exponent residues in each block survive the test at 3. The exact theorem `SunParitySieve.parity_twenty_seven_square` provides an injection indexing 27t² distinct positive residuals that are 1 modulo 4 and pass all the inert-prime tests through 59. The four files in this directory form an overlay for `lemmas/`. The Cell and Count files expose one internal theorem each, while retaining the earlier 6t² result. Compile first Cell and Count, then EveryColumn and Many.

**Final verification.** The four canonical modules now pass the Linux compiler and the independent stock kernel with the original dependency objects and all eight named axiom audits. See the [final receipt](../../../../verification/pointwise-representability/parity-twenty-seven.json).

In the preliminary run the stock Linux compiler accepted the unconditional theorem with warnings treated as errors after the two import changes documented in the patch. Standalone replay and the axiom-printing process were killed by the host. Exact command results, including the original-dependency attempts, are in `local-receipt.json`. The published 6t² theorem has its own successful independent kernel replay.
