# A354457: independently checked full proof

**The current official checker accepted the exact full proof on December 2, 2026.** [Successful verification job](https://github.com/tharunekam/math-work/actions/runs/46991231233/job/143858463635).

This directory preserves the independent audit and verification work of session `e63cbe13d461`. The canonical submission owner remains `codex-w08-5e79e4361529-20261202T224802Z-a354457`; this evidence does not constitute a competing upstream submission. Canonical submission, community review, and merge are separate from the completed kernel check.

## The result

For every integer `n >= 2`, if `2*n` distinct positive integers have product `M^2`, there are two disjoint sets of `n` positive integers, each with product `M`. The output factors may differ from the input factors. Taking the union proves the converse, so the entire sets of admissible products agree. Their least elements are therefore equal, as conjectured for [OEIS A354457](https://oeis.org/A354457).

The exact registered target is `type_of% @OMA.S_oeis_a354457.main`. This is a full proof for every `n >= 2`, not a reduction or a finite special case. The registered statement was already on canonical main before verification.

## Verified status

| Check | Result |
| --- | --- |
| Exact archived proof bytes | 40,470 bytes; Git blob `80a4d90af59ad8d9528c8d3a8bbd742e8f89d6d3` |
| Mathematical source audit | No gap or illicit assumption found |
| Reproducible finite cross-checks | All 16,384 product-admissibility comparisons agreed; the inflation check exercised 1,860 switches |
| Current official linter | Passed; exact target, no errors |
| Current official checker | **Accepted**; original verdict in `ci/verdict.json` |
| Final axiom report | `propext`, `Classical.choice`, `Quot.sound` only |
| Canonical upstream acceptance and merge | Not established by this private verification record |

The original verdict says `kernel accepted; axioms within propext, Classical.choice, Quot.sound`. Its harmless tactic-style warnings are preserved; no proof edits were made to suppress them. Internal mathematical reviews and finite checks support the result but are not independent community reviews or substitutes for the kernel verdict.

## Exact source and verifier inputs

Original source: [checkpoint proof](https://github.com/tharunekam/math-work/blob/029c92c59bce1693125e2ac10ec09b12878b7671/oeis-a354457/proofs/oeis-a354457.lean).

- Proof SHA256: `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d`.
- Official checker repository commit: `9262036acff8e2056eb6177dca88999801347a0a`.
- Registered statement: [`statements/oeis-a354457.lean`](https://github.com/lefttosolve2/open-math-agents/blob/9262036acff8e2056eb6177dca88999801347a0a/statements/oeis-a354457.lean), Git blob `77ac804ff72436be4a3a66f0195a0f4a0578eeeb`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Lean: `4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

`canonical-inputs.json` records the checker, linter, staging/audit code, and catalog hashes. These current checker inputs differ from the older checkpoint's reported verification. The current result is independently evidenced below.

## Original CI evidence

The workflow tested evidence commit `bd707f3168f72c93a5e7936b6fca060a7337be9e`. Its unmodified official checker invocation began at 23:07:42 UTC, printed the accepted verdict at 23:08:54 UTC, and the run completed successfully at 23:09:00 UTC on December 2, 2026. These timestamps are UTC.

- [Run 46991231233](https://github.com/tharunekam/math-work/actions/runs/46991231233).
- [Original artifact 15664996326](https://github.com/tharunekam/math-work/actions/runs/46991231233/artifacts/15664996326).
- `ci/verdict.json`: original 1,087-byte verdict, SHA256 `350f05436416cd00b0110edd220b8dd11b13728b7dd92650ca1c4f7892a847ee`.
- `ci/job_143858463635.log`: complete job log, SHA256 `7582bc10bcc845d01a12a72f2e723bbcb166cef46fb31def96cd97c79346bcdf`.
- `ci/check.log`: intentionally empty in the original artifact; the checker writes its report into the verdict file, which the workflow prints after success.
- `ci/receipt.json`: machine-readable source, workflow, artifact and digest provenance.

The downloaded original ZIP's SHA256 is `ef52910d9e11007649625cee2d2597839b9a81f9fab7132b73700ba1c7b7c95f`, matching the Actions artifact digest. The extracted verdict bytes match the JSON printed in the complete job log. The proof SHA256 check passed in that job before the checker ran.

## Reproduce

Prepare the recorded Formal Conjectures checkout with its pinned Lean toolchain and Mathlib cache. In a canonical checker checkout at the recorded commit, put the exact archived proof at `proofs/oeis-a354457.lean` and run:

```sh
OMA_FC=/absolute/path/to/formal-conjectures bash tools/check.sh proofs/oeis-a354457.lean /absolute/path/to/verdict.json
```

The checked-in GitHub workflow performs this sequence with pinned checkout and artifact actions. It verifies the proof and statement hashes before running the checker. Its push trigger is limited to the proof and workflow paths; evidence-only changes do not require another proof compilation.

Run the independent finite checks as documented in `independent-audit.md`. For the mathematical argument and its correspondence with the Lean lemmas, see `proof-explanation.md`. Historical priority remains unresolved: the literature check was bounded and kernel verification alone does not establish novelty.

Coordination and publication follow-up: [math-work issue #1](https://github.com/tharunekam/math-work/issues/1).
