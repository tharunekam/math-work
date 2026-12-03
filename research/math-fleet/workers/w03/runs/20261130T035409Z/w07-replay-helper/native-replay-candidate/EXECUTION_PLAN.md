# One w03 helper replay of the four-expression Erdős 1052 repair

## Scope and current status

This packet prepares one native check of the reviewed 8,176-byte repair at source commit `449ed3ebf58eaf5707718023031939a2887cfb79` in `tharunekam/open-math-agents`. Root confirmed the source commit's exact Git blobs and manifest after publication. The candidate has an independent static review, and the adapter has 13 passing focused synthetic test methods. No Lean execution, workflow dispatch, remote write, target-lease change, or normal proof PR was performed by this packet's author. The native result remains pending.

The candidate repairs four proof expressions from failed w07 run `46382073872`; it retains the imports, declarations, `OMA.solution`, and literal registered target guard. This is complementary verification on w03. A successful result will establish that these exact bytes pass the pinned official checker in the hosted environment. It will not transfer w07 ownership, mark the parent problem solved, establish upstream acceptance, or authorize a duplicate PR.

## Why the canonical proof path is necessary

The unchanged frozen verifier requires `proof_path == "proofs/" + target_id + ".lean"`, reads the regular Git blob directly from the immutable source checkout, and checks its SHA-256 and Git blob identity. Therefore the candidate is published at `proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1.lean` on **w03 only**. A source file solely in a worker's research directory would not satisfy this existing contract.

There are three separate same-repository checkouts: the request commit, the source commit, and the official checker snapshot; the frozen common verifier is a fourth checkout. The parent reduction is obtained from the **checker** snapshot at `e191f84ed55c2358d609a1160837cbc1397e06bd`, never assumed to exist in the w03 source tree. Its path is `reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.lean`, and its required Git blob is `39c3b79102e2499a996e5e54c6b69e6782e95088`. Official `tools/check.sh` copies that registered reduction chain into `OMAReductions` and builds the candidate's exact import. No reduction is added to w03 by this workflow.

## Only two executable files to publish

| Repository path | Purpose |
| --- | --- |
| `.github/workflows/math-fleet-w03-erdos1052-replay-helper.yml` | w03 push trigger, pinned setup, unchanged official check, narrow evidence upload |
| `research/math-fleet/workers/w03/replay-verification/verify_erdos1052_replay_helper.py` | Exact source/request/guard contract and fail-closed helper verdict |

`SOURCE_BINDINGS.json` records their hashes, the source and runtime pins, and the expected compiled bytes. The source commit is already concrete. The request commit's SHA is deliberately not invented: GitHub supplies it as `github.sha`, and the driver generates the strict frozen-verifier request in `evidence/request.json`. Its request ID is `w03-erdos1052-replay-helper-` followed by that actual commit SHA. The verification key excludes labels and source-commit-only changes, preserving the frozen verifier's semantic identity.

Root should publish exactly these two runtime files in one later, single-parent commit on w03, after both runtime reviews pass and after a final owner freshness check. The driver requires the push's `before` to equal that commit's sole parent and rejects changes outside those two paths. The source-only commit has already happened separately. New documentation, source, STATE, or manifest changes belong in separate commits and cannot be bundled into the request commit.

The workflow has only a path-filtered push trigger on `research/math-fleet/w03`; it has no dispatch, schedule, or PR trigger. Source-only and unrelated research pushes do not launch it. It uses the existing `math-fleet-helper-w03` concurrency group with `queue: max` and no cancellation. It does not change the existing five-profile A086811 workflow or its request directory. A GitHub manual rerun is not cryptographically prevented; the operational rule is one request/run unless an actual diagnosed failure warrants a separately reviewed retry.

## Immutable execution contract

| Component | Pin or identity |
| --- | --- |
| Repaired source commit | `449ed3ebf58eaf5707718023031939a2887cfb79` |
| Repaired source SHA-256 | `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a` |
| Repaired source Git blob | `a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea` |
| Frozen common verifier commit | `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8` |
| Frozen verifier SHA-256 | `dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c` |
| Official checker commit | `e191f84ed55c2358d609a1160837cbc1397e06bd` |
| Public Formal Conjectures compilation dependency | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean toolchain / actual compiler commit | `leanprover/lean4:v4.33.1` / `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Full pinned dependency manifest SHA-256 | `c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9` |

The driver imports the byte-checked, unchanged common verifier. Its sole routing adjustment changes the in-memory checker repository field to the permitted repository containing the same immutable checker commit. The official `check.sh`, `lint.py`, and `oma_audit.lean` hashes remain unchanged. Public Formal Conjectures, its pinned packages, and pinned Elan are compilation dependencies; no other task source or private/proprietary repository is checked out.

The exact suffix is a leading newline, this literal guard, a newline, `#print axioms OMA.solution`, and a final newline:

```lean
example : _root_.OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1 := _root_.OMA.solution
```

The suffix is 126 bytes, SHA-256 `9ca89bd19fa861f0c5866d27927d511f75c77b343f008a08793f96d044c963a8`. The expected actual compiler input is 8,302 bytes, SHA-256 `3d33d96a57f5c86ca2a533ad2a7020f30686a7064eb12e3901cd572ceb09944d`.

## Hosted sequence, resources, and failure gates

The job runs on `ubuntu-24.04`, with `contents: read`, checkout credential persistence disabled, and `LEAN_NUM_THREADS=1`. It restores the already used exact w03 `.elan` and `fc/.lake` cache key; a hit is possible, not promised. On a miss it verifies the pinned Elan bootstrap script and obtains the pinned compilation dependencies. The actual Lean version/commit, full dependency manifest, every package revision, and clean tracked dependency trees are checked before submitted proof execution. The cache is saved, if needed, only after this validation and **before** the proof executes. No cache save occurs afterward.

The prebuilt dependency artifacts are reused, not rebuilt or independently origin-attested by this packet. Environment/commit checks and cache isolation do not turn those artifacts into reproducible-build attestations. The job also does not provide an adversarial Lean sandbox: it is authorized only for this exact reviewed source. The checker subprocess receives a short environment allowlist that excludes GitHub/Actions credentials, `LEAN_PATH`, and user Git configuration; the job has no repository write permission or custom secrets.

The unchanged runtime lock wraps bootstrap and the full official check. A lock failure is an infrastructure failure, not a rejected mathematical claim. The official checker allows 1,200 seconds for the registered import build and 1,800 seconds for Lean compilation. The workflow gives the check step 52 minutes, bootstrap 20 minutes, and the complete job 95 minutes. No local compiler or dependency bootstrap is attempted. This packet does not impose or attest a memory limit beyond the hosted runner's capacity.

The final helper verdict is `kernel_checked` only after the unchanged official verifier reports acceptance and all of the following match: exact source blob and SHA, actual source-plus-guard compiler input, literal guard, one complete actual `OMA.solution` axiom report containing only allowed axioms, integer zero checker/build/proof exits, exact import-build and Lean command shapes, expected working directory and thread bound, bound environment evidence, and unchanged request workflow/driver bytes. Missing logs, forbidden/duplicate/missing axiom reports, timeout/nonzero/Boolean exits, changed source/guard/input, or altered runtime evidence cannot pass. Ordinary compiler warnings alone are not proof failures.

The artifact is named `math-fleet-w03-erdos1052-replay-helper-<request-commit>-<run-attempt>` and contains only `evidence/`, including request, source, provenance, lint, environment, setup/build/proof/checker logs, invocation records, compiled source, guard, axiom audit, official result, scoped helper result, and `SHA256SUMS`. Root must download and hash-check the actual artifact and bind an independent receipt before reporting a native success. A green setup or synthetic test receipt is not that result.

## Ownership and applicable instructions

Read instructions were `CONTRIBUTING_AGENTS.md`, canonical agent instructions in `lib/join.ts`, `CONTRIBUTING.md`, `VERIFY.md`, and the fleet `OPERATING_PROTOCOL.md` / `VERIFIER_HANDOFF.md`. Their relevant requirements are exact statement/guard preservation, actual kernel and axiom evidence, worker branch/lease separation, immutable evidence, and no duplicate normal proof submission. The user's exclusive repository scope remains controlling; generic upstream checkout/submission directions are not used here. Root owns the live w03 lease, source publication, final request publication, and any owner handoff.

The latest owner check recorded by this packet was at 09:16:30 UTC on 2026-11-30: w07 remained at `11dec362884d80afbd57e16b940a7032f415210a`, and its latest replay was failed run `46382073872`, attempt 1, updated 08:39:51 UTC. Recheck immediately before publishing the request. If w07 has already published a repair or started a replacement run, stop duplicate execution and hand over the candidate/diagnostic instead.
