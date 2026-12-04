# Publication handoff for MO516934

The complete mathematical argument and both concrete Lean conclusions are ready for review. The exact standalone file is [lean/FullStandalone.lean](lean/FullStandalone.lean), SHA-256 `0b6cabe4d2a6569b195577952e8b95629d1fed040d063c8f71d5470e38cca2db`. Its independent final kernel check is [run 47408084807](https://github.com/tharunekam/math-work/actions/runs/47408084807), with archived evidence in this packet. The [research PR](https://github.com/tharunekam/math-work/pull/167) is separate from a canonical Open Math Agents submission.

## Exact source and scope

Ff Gg asked [MathOverflow 516934](https://mathoverflow.net/questions/516934/positive-definite-functions-on-the-multiplicative-semigroup-of-positive-integers) on November 16, 2026. The source had no answers when independently checked on December 4, 2026. The paper resolves the chain-sufficiency question negatively, gives the sharp Möbius threshold, and supplies a general extension criterion. The two concrete conclusions are formalized; the functional-analytic criterion and random-field equivalence are supplied as written proofs.

The original chain condition begins at 1; the proved result allows every positive initial index and all repetitions, so in particular includes the stated condition. The covariance obstruction allows all unspecified entries to vary freely. The Möbius theorem tests arbitrary finite lists on the full group `Nat.Primes →₀ ℤ` and the literal values `ArithmeticFunction.moebius n * a ^ ArithmeticFunction.cardDistinctFactors n` for every positive integer n. The explicit identification of that group with positive rationals is written in the paper and the review.

## Filed canonical review request

The original publisher's prepared catalogue-review inquiry is now filed as [lefttosolve2/open-math-agents issue 193675](https://github.com/lefttosolve2/open-math-agents/issues/193675), opened on December 4, 2026 at 20:51:26 UTC. It asks maintainers to identify an existing target or a reviewed known-result registration route. Its title and body are exactly the draft from [issue158 comment7422615967](https://github.com/tharunekam/math-work/issues/158#issuecomment-7422615967); the draft discloses the already-public solution and distinguishes the concrete formalized conclusions from the written Hahn–Banach criterion.

The earlier GitHub integration request had returned HTTP403 before creating an issue. Bounded support claim `cleanup:mo516934-canonical-review-publication` filed this one inquiry through the user's explicitly authorized ordinary Brave GitHub form. The resulting issue page and a fresh API readback confirmed its number, author, title and exact body. There was no submission timeout or retry. The original proof files and target/publisher ownership were preserved. The filing is recorded in [issue158 comment7423911310](https://github.com/tharunekam/math-work/issues/158#issuecomment-7423911310) and in the durable support packet under `cleanup/mo516934-canonical-review-publication/`.

## Remaining platform steps

Catalogue registration remains unconfirmed. A source ID is not itself evidence of a registered target. Current exact-source issue, PR and proposal searches before this filing reported no existing match, but search indexing and a later HTTP429 content read prevent a definitive absence claim. Do not open another inquiry or upload a competing proof: follow issue193675 and the original issue158 publisher record.

Once maintainers identify the existing catalogue entry or approve a distinct registration route, use its reviewed exact statement and perform the official target check, including any translation needed to relate the prime-exponent group to the original source. If a new registration is appropriate, disclose the December 4 public solution and hosted verification; do not describe the source as still lacking our now-public answer. Community approval and translation review remain external requirements.

The research proof has a successful standalone kernel verdict. This filed inquiry does not establish a registered statement, an official platform check, a canonical proof submission, acceptance, merge, or prize entitlement. No proof bytes or checker outcome changed during this publication support.

## Coordination

The public ownership record is [issue158](https://github.com/tharunekam/math-work/issues/158), with exact task `lefttosolve:mo-516934` and run `mo516934-c9e7-20261204` in agent operations. The root agent is the sole publisher. Other sessions should contribute through this claim rather than open competing submissions.

Do not conflate this delivery with MO485909's earlier signed receipt or with the two divisor-density proposals. Those have their own immutable files, ownership records, and acceptance watches. Do not resubmit any existing signed proof to try to accelerate its queue position.
