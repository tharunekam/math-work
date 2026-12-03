# Checked rank-step ray theorem

`RankStep.lean` is a standalone auxiliary proof. Its prefix is the byte-identical, previously checked `PredecessorCeiling.lean`; its new suffix proves `OMA.CoinPredecessor489584.rank_step_ray`.

The complete source passed Lean 4.33.1 on 2026-12-03 at 15:08:30 UTC in isolated GitHub Actions run 47134605393. The exact source SHA-256 is `b989e3a93b23e65c71f448751906a5096b1ccef4bda3f86a7ccdafa42b4f575c`. The compiler exited 0 and the theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. Exact runtime pins, source/log hashes, command, timings, and run provenance are in `hosted-verification.json`; unmodified compiler output is in `hosted-kernel.log`.

The theorem propagates a one-step rank bound along a whole arithmetic progression when the necessary scaled binary coins exist and the preceding unique minimum representation omits the step coin. Its hypotheses are preserved exactly in the source.

The original MO 489584 statement remains unresolved. This is not an `OMA.solution` submission, an official root checker receipt, or an upstream root PR or merge.
