# Checked replay substep and reviewed first-row recurrence

## Actual native replay result

The repaired registered replay substep passed the unchanged pinned official checker in [run 46390774112](https://github.com/tharunekam/open-math-agents/actions/runs/46390774112), attempt 1. The [independent actual receipt review](w07-replay-helper/native-46390774112/TRIAGE_ACTUAL_REPLAY_RECEIPT_REVIEW.md) verifies the downloaded artifact, exact source and guard, compiler input, invocation exits, environment pins, and the actual axiom report.

| Identity | Exact value |
| --- | --- |
| Request commit | `2700c76c5ded8e66c39e099b84f487c02fd0311a` |
| Source commit | `449ed3ebf58eaf5707718023031939a2887cfb79` |
| Source SHA-256, 8,176 bytes | `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a` |
| Actual compiler-input SHA-256, 8,302 bytes | `3d33d96a57f5c86ca2a533ad2a7020f30686a7064eb12e3901cd572ceb09944d` |
| Actual guard SHA-256, 98 bytes | `1cb01dc559228acd0a466e649300211d4599e50c8e439696f0fbcb606658e8de` |
| Artifact ZIP SHA-256 | `bcbb3bac6c90222950ed2dcd7b29eaa4e2cb969cc7c83153a2281aec97f28fdc` |
| Independent receipt JSON SHA-256 | `36a5b35d02050faefadc7fddc9ac203608d4f63e7b22e123f4fd8a2190207ad4` |

The actual proof log contains exactly one `OMA.solution` report, with only `propext`, `Classical.choice`, and `Quot.sound`. The lint, registered-parent build, proof, and checker exits are integer zero. Actual Lean is 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; the frozen checker, registered reduction blob, full dependency manifest, and all nine package revisions match the reviewed contract. The only proof diagnostic is a linter warning.

This receipt establishes the exact `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1` replay substep against its original registered target. It makes no claim of parent-problem completion, catalog acceptance, upstream acceptance, or mathematical novelty. The dependency environment was measured before proof execution. Reused prebuilt artifacts were not independently origin-attested, and no post-proof dependency audit or adversarial-sandbox guarantee is asserted.

All 27 UTF-8 artifact files are preserved under [native-46390774112/artifact](w07-replay-helper/native-46390774112/artifact/SHA256SUMS), including the 26 checksummed members and `SHA256SUMS` itself. The ZIP binary is not duplicated. Logs retain their original bytes, including the 65 carriage-return bytes in `setup.log`. Archived installer/observer scripts are evidence under the run directory and do not create live executable workflow paths. Embedded public dependency, licensing, and troubleshooting URLs are original build provenance, not additional project-source retrievals.

The earlier `ROOT_NATIVE_BINDING.json` is preserved unchanged as a historical root receipt. Its statement that independent review was pending is superseded by the separately frozen triage approval linked above. The earlier preparation summary's in-progress observation is likewise historical; this summary records the subsequently reviewed actual result. Failed-run evidence remains separately preserved.

## First-row recurrence and exact sign obstructions

The [new mathematical packet](nonnegativity/first-row-prime-recurrence/FIRST_ROW_PRIME_RECURRENCE.md) derives exact coupled prime-extension formulas for the odd-core series `A=R^(-1/2)-R^(1/2)` and `B=(R^(-1/2)+R^(1/2))/2`. Averaging retains the same-core products and every relevant prime normalizer. It does not replace expectations of products by products of expectations.

The second substituted term in the first-row recurrence is exactly `-1/[2(p+1)]` at degree `2p` and `+1/[8(p+1)]` at degree `2p+1` for every odd prime p. A separate central-binomial argument proves a conditional response-sign reversal for every such prime. Mixed-divisor factors contribute signed first-activation corrections and are retained throughout.

At the actual degree-seven cutoff, the prescribed eight states from primes `{3,5,7}` give

\[
A_{1,3}=\frac18,\quad A_{1,7}=\frac{251}{3072},\quad
A_{3,7}=\frac{215}{24576}>0,
\]
\[
A_{3,7}-A_{1,3}A_{1,7}=-\frac3{2048}.
\]

The same covariance identity holds for the completed Gamma kernel. It refutes the proposed product-of-means lower bound while keeping this entry positive. The [independent noncontributor review](nonnegativity/first-row-prime-recurrence/independent_review/COORDINATOR_FIRST_ROW_REVIEW.md) checks the symbolic universal identities and separately reproduces the eight-state arithmetic by literal Euler products and algebraic square roots/reciprocals, without importing the author's logarithmic recurrence.

The final signed prime-extension budget is an exact equivalent condition for first-row nonnegativity. Its general inequality is unproved by this work; no general first-row, completed-kernel, or full-coefficient sign theorem follows from these obstructions or finite values. This packet is ordinary mathematics and bounded rational arithmetic, not a Lean formalization or coefficient-range scan.

## Additive publication scope

These files are additions under the existing w03 run in `tharunekam/open-math-agents`. They leave the frozen quarter/replay-plan packet, live workflow and driver, source proof, and previous mathematical packets unchanged. The first-row packet depends on the existing full-power report and the quarter-obstruction report being co-published in the companion payload. Root owns final manifest/STATE integration and every repository mutation.
