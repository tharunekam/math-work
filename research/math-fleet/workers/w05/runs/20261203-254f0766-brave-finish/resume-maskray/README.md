# Binary-mask ray extraction

`MaskRay.lean` contains the byte-identical checked `RankStep.lean`, followed
by a checked suffix. It states that a failed payment formed from one
actual coin at least `2^k` and distinct binary powers below `2^k` contains
a minimal failed submask. Its least digit is the step of a whole ray whose
rank is bounded by the surviving mask cardinality, and its scaled binary
chain is available through `2^k`.

The new declaration is `OMA.CoinMaskRay489584.failed_mask_ray`. The complete
source passed Lean 4.33.1 in GitHub Actions run 47141322575, exiting 0 on
2026-12-03 at 15:42:04 UTC. It uses only propext, Classical.choice, and
Quot.sound. Its exact source SHA-256 is
`ec30b83e84af9cfc01a48a19131e159b8f03cd547646cbe1cf921fa51947f39d`.
The complete compiler log and source/runtime/run provenance are in
`hosted-kernel.log` and `hosted-verification.json`.

The original MO 489584 root remains unresolved. This is an auxiliary kernel
receipt, not an official root checker acceptance or an upstream submission.
