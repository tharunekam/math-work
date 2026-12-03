# Independent review of the isolated w03 helper runner

## Verdict and exact scope

**Approve the frozen workflow, runner and request for one hosted verification attempt of the exact reviewed helper and original statement guard.** No blocking defect was found. This is a review of the execution and evidence boundary, not a compiler result. The reviewer did not execute Lean, and the synthetic test receipts are not mathematical evidence.

The source request binds commit `714d8435802e88e95d2f27c22ad39298fee03c36` in `tharunekam/open-math-agents`. The helper is a conditional finite weighted-divisor identity and its parity corollary. It does not establish the complete A086811 integrality argument, nonnegativity, or the catalog conjunction.

| Artifact | SHA256 |
| --- | --- |
| `.github/workflows/math-fleet-helper-w03.yml` | `b1f3199dfe0ae488f2802f5d1790f125e7da03c0688dc8c8f4795458fd5076ea` |
| `research/math-fleet/workers/w03/verification/helper_runner.py` | `344024bf78fef7a3d3ef489fdcb6f0f72c5a33e2660a87d778fb6fa1a0b07bb4` |
| `research/math-fleet/workers/w03/verification/request.json` | `eadba621e15e6e947b4b9e96c063d0702ba4383e0f4ab12bceeedd8d37186e5f` |
| `WeightedDivisorParity.lean` | `c896d2b74f358f8f9bcd7519d03038078728fc75e9de56095963e5d7c39bce41` |
| `WeightedDivisorParityGuard.lean` | `3bf37b9a83049d5a7d43f3681a87f4fc859a03c21906252ca19d0b28d93315d1` |

The review is independent of the runner's implementation author. The reviewer read the entire runner and workflow, compared the actual helper and fixed guard, reran the author's focused tests, and authored separate finalization tests. Changes to executable files, helper bytes, guard bytes, or the request require review of those changes. This verdict does not certify arbitrary future Lean submissions.

## Repository and execution confinement

The workflow triggers only on pushes to `research/math-fleet/w03` affecting its own workflow or `research/math-fleet/workers/w03/verification/`. Its job also checks the repository and full ref. The Python validator checks repository, event kind, ref, nonforced/nondeleted event, exact parent/before and head/after correspondence, and a single-parent request commit. The commit's changed paths must stay inside the verification directory or the one workflow path. Consequently, a request commit must not also change a worker STATE file; a subsequent STATE update belongs in a separate commit.

Task source is fetched from the fixed permitted repository at a full immutable commit. The helper and guard paths are fixed under w03's `runs/20261130T035409Z/integrality/` directory. Request fields are exact and typed, duplicate JSON keys are rejected, and theorem names are fixed. The request identifier is bounded to safe lowercase letters, digits and hyphens. Git tree metadata must identify a regular nonexecutable blob, and both SHA256 and Git blob identity must match the bytes read directly from the commit. Paths and theorem names cannot inject shell arguments or redirect task work.

The external checkouts and downloads are explicit public compiler dependencies: pinned formal-conjectures, Mathlib and its transitive packages, and Lean/Elan bootstrap. They are dependency setup, not instructions to inspect, modify, publish in, or work on another project. No official checker repository is checked out. The runner has no remote write operation. All project evidence stays in the job's `helper-evidence/` directory for upload to this repository's workflow run.

## Exact mathematical statement guard

The two guard statements match the intended arithmetic lemma: natural `M` and `p`, integer-valued `A`, positive `M`, prime `p` dividing `M`, vanishing `A d` for divisors divisible by `p²`, and `A (p*u)=A u` for p-free divisors. The first conclusion is the weighted-divisor pairing identity. The second adds `Odd p` and concludes integer evenness. Neither replaces the intended statement with a different target.

The guard is protected by a fixed SHA256 and Git blob in the runner as well as in the request. The combined input includes the exact raw guard bytes, then deterministic named copies of its two examples. Only the leading `example` keywords are changed in those copies. The two source theorem names and both named guard declarations are printed for transitive axioms. This supplies evidence about the original intended types as well as the source theorem declarations.

The reviewed source itself contains ordinary arithmetic proofs, the Mathlib import, and no I/O or metaprogramming command. The preflight rejects obvious proof shortcuts, runtime commands, strings, extra imports and syntax changes, and refuses an unterminated comment that could swallow appended guards. These checks support this reviewed lane; they are not a complete security sandbox for adversarial Lean code.

## Compiler, axioms, and verdict semantics

The runner binds formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the full dependency manifest SHA256 `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9`, all nine dependency revisions, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1 with compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Actual executable version output is checked; dependency source trees must be clean before helper execution.

The compile command is the explicit workspace Elan Lake executable running `env lean` on the generated helper file in the pinned dependency checkout. The evidence binds that exact command, working directory, one-thread setting, complete source/guard/generated input bytes, and actual compiler input after the subprocess exits. The finalizer requires an integer exit code and boolean timeout flag; unfinished, nonzero or timed-out invocations cannot pass. It also checks actual recorded Lean version, exact request/provenance identity, complete workflow/runner file identities, and compiler log errors.

Exactly one complete axiom report is required for each of the four declarations. Missing or duplicate reports, records that fail the prescribed complete-line format, and forbidden axiom names fail. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`; `sorryAx` and the native decision axiom used in a negative test fail. A successful receipt means that these exact helper and guard declarations compiled under the recorded trusted Lean environment with the stated axiom policy. It is not official catalog acceptance.

Every verdict carries `catalog_target_completed=false`, `integrality_conjunct_verified=false`, `nonnegativity_verified=false`, `official_checker_used=false`, `upstream_acceptance_observed=false`, and `new_mathematical_result_claimed=false`. A documentation-only change has an explicit skip status and does not claim compilation. The final gate accepts only that skip or `kernel_checked`; fault and rejection statuses fail the job. Evidence upload precedes the gate so a failed attempt remains diagnosable.

## Permissions, cache, and exposure

Workflow permissions are exactly `contents: read`. Actions are pinned to full commits. Every checkout uses `persist-credentials: false`; there is no project secret reference, deployment, branch write, PR comment, or arbitrary remote command. Lean receives only a small environment allowlist plus `LEAN_NUM_THREADS=1`; GitHub/Actions token variables and unrelated inherited variables are excluded. Compiler stdout goes to a file, not a direct GitHub workflow-command stream.

The cache has an exact w03-specific key bound to platform and compiler/dependency pins, no broad restore prefix, and only contains `.elan` and the dependency checkout's `.lake`. The authorized save happens only after dependency identity checks and before any helper executes. No cache save occurs after helper compilation, and proof/evidence directories are outside the cache paths. This avoids caching helper effects in the trusted bootstrap save.

The environment filter is not an operating-system sandbox: the process retains the runner's ordinary filesystem and network access. The approval therefore remains tied to the reviewed arithmetic source. The public toolchain, downloaded build artifacts and trusted branch cache are ordinary dependencies in the trust boundary; this review does not assert their supply-chain integrity beyond the implemented pin, version and source checks.

## Verification performed

The implementation author's 13 test methods were rerun successfully. They cover fixed repository/path/pin/ref/request fields; duplicate and unknown JSON fields; symlink/executable blob modes and byte mismatches; unsupported proof shortcuts and unclosed comments; request commit boundaries; removal of credential/injected Lean environment fields; source identity; all four required axiom reports; nonzero/timeout exits; and missing/tampered compiled evidence.

The independent `test_finalization_independent.py` passed **26 of 26** synthetic cases. Additional explicit gates included missing environment records, Boolean exit code, non-Boolean timeout, wrong command or working directory, a credential-forwarding flag, incomplete or changed verifier identity, compiler errors despite zero exit, altered raw/named guards, and changed actual compiler input. It also checks that all complete-target flags stay false and the final gate's exit status matches the verdict.

`FINALIZATION_TEST_RESULT.json` records the exact tested hashes and states that no compiler was executed. Its positive fixture is deliberately synthetic, only to exercise finalization logic. Git/source and dependency checkout boundaries are mocked in that harness. Actual hosted compilation remains the next decisive test; the workflow must report its observed success or failure before any kernel-check claim is made.

No further optional tests are required before that bounded hosted attempt. No remote mutation was performed by this reviewer.
