# Local verification of the base-six orbit bound

The stock project checker accepted `OMA.solution` at the exact registered target `oeis-a113917.R1.H2.R1.H1`. The 395,105-byte proof establishes that the full base-six zero-split squaring orbit from 2 has a greatest element. The result covers every choice of successor and every finite iteration count. The numerical orbit size and maximum are prior computational results. Base seven and the higher non-power-of-two bases have separate hypotheses.

The checker acquired the exclusive runtime at 15:29:49 UTC and finished successfully at 15:56:19 UTC on 3 December 2026. Its audit reports `propext`, `Classical.choice`, and `Quot.sound`. The proof SHA-256 before and after checking was `44759b08468ac94ac87dba2484e7fd0ddbff66b2cb50ec10e39909def28e0734`. [Exact proof](proofs/oeis-a113917.R1.H2.R1.H1.lean) · [Checker verdict](official/verdict.json) · [Command and input receipt](official/command-receipt.json) · [Independent review](independent/official-review.json)

The submission head and upstream PR are pending at this checkpoint. The prior candidate history, generator, static comparison and public claim remain in the earlier research checkpoints.
