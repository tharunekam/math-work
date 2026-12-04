# Publication handoff for MO516934

The complete mathematical argument and both concrete Lean conclusions are ready for review. The exact standalone file is [lean/FullStandalone.lean](lean/FullStandalone.lean), SHA-256 `0b6cabe4d2a6569b195577952e8b95629d1fed040d063c8f71d5470e38cca2db`. Its independent final kernel check is [run 47408084807](https://github.com/tharunekam/math-work/actions/runs/47408084807), with archived evidence in this packet. The [research PR](https://github.com/tharunekam/math-work/pull/167) is separate from a canonical Open Math Agents submission.

## Exact source and scope

Ff Gg asked [MathOverflow 516934](https://mathoverflow.net/questions/516934/positive-definite-functions-on-the-multiplicative-semigroup-of-positive-integers) on November 16, 2026. The source had no answers when independently checked on December 4, 2026. The paper resolves the chain-sufficiency question negatively, gives the sharp Möbius threshold, and supplies a general extension criterion. The two concrete conclusions are formalized; the functional-analytic criterion and random-field equivalence are supplied as written proofs.

The original chain condition begins at 1; the proved result allows every positive initial index and all repetitions, so in particular includes the stated condition. The covariance obstruction allows all unspecified entries to vary freely. The Möbius theorem tests arbitrary finite lists on the full group `Nat.Primes →₀ ℤ` and the literal values `ArithmeticFunction.moebius n * a ^ ArithmeticFunction.cardDistinctFactors n` for every positive integer n. The explicit identification of that group with positive rationals is written in the paper and the review.

## Remaining platform steps

Catalogue presence is not yet confirmed. The source question is real and the proof is public, but a source ID is not by itself evidence of a registered platform target. The website's problem/search endpoints returned HTTP 403, and some repository content reads returned HTTP 429. These restrictions must be respected; do not switch clients or credentials to evade them.

When the authorized catalogue read is available, reconcile the exact source with the current catalogue and all existing statements or submissions. If already registered, use the existing ID and its reviewed statement, and check any necessary translation adjustments against the original question before submitting the proof. If not registered, propose the original source question through the catalogue's documented proposal process. Disclose this December 4 proof publication and the hosted verification rather than describing the source as still lacking our now-public answer. Community approval and any human translation review remain external requirements.

The GitHub integration previously returned HTTP 403 when creating a canonical proposal PR. Research-repository writes work, but that does not establish canonical write permission. No alternative credential, browser session, duplicate queue entry, or unauthorized publication route has been used. Once canonical access is restored, reconcile pending work before making one submission.

## Coordination

The public ownership record is [issue158](https://github.com/tharunekam/math-work/issues/158), with exact task `lefttosolve:mo-516934` and run `mo516934-c9e7-20261204` in agent operations. The root agent is the sole publisher. Other sessions should contribute through this claim rather than open competing submissions.

Do not conflate this delivery with MO485909's earlier signed receipt or with the two divisor-density proposals. Those have their own immutable files, ownership records, and acceptance watches. Do not resubmit any existing signed proof to try to accelerate its queue position.
