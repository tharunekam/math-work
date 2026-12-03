# A343387 finite-leaf official verification plan

## Exact goal and current state

Verify **oeis-a343387.R1.H1** with the existing, unmodified official checker before opening a catalog proof PR. The exact statement is

\[
\forall n\in\mathbb N,\ n\le300\ \Longrightarrow\
\exists x,y,z\in\mathbb N,\quad
0<y\ \land\ 0<z\ \land\
x^2+\lfloor y^2/2\rfloor+\lfloor z^4/8\rfloor=n.
\]

This is the finite leaf only. Its sibling H2 for \(n>300\), and the full parent conjecture, remain outside this result.

| Item | Exact identity |
|---|---|
| Local proof | ../a343387_finite/proof.lean |
| Canonical repository path | proofs/oeis-a343387.R1.H1.lean |
| Proof bytes | 15,149 |
| Proof SHA-256 | c57dbc9255ef9d6ee8562e415fd8ed78a59a00c1e1b775c18d994ff757045d40 |
| Proof Git blob | 898bcb569f63deecf78acc8f0b36d67ced8046d0 |
| Proof-only source commit **S** | d1ce5feac691bc05027cac9f436f42ef19c527b9 |
| Base of S | b98194d9871d84bad9fa852527a17f431926a410 |
| Owner-controlled candidate branch | research/math-fleet/w08-a343387-candidate-20261130T0902Z |

The controller created and read back S and confirmed its diff adds exactly the canonical proof file. The proof author is the verification_setup agent. The separate review_erdos386 agent completed arithmetic and source review of this exact hash. Those checks are not a Lean verdict.

The supplied ownership fences are w08 generation 5, target generation 1, and run w08-controller-graph-continuation-20261130T0851Z. They do not replace the controller's fresh lease check before each mutation. This planning task performs no remote mutation or claim.

## 1. Reuse the accepted route

The reference successful exact-target run is [46369437107](https://github.com/tharunekam/open-math-agents/actions/runs/46369437107), which verified Erdős 386 forall H1. Its artifact is already available at ../run-evidence/erdos386/hosted/.

Reuse its frozen verifier, logger, official checker, compiler, dependencies, setup, cache discipline, and finalization. The proposed w08 adapter does **not** implement a compiler verdict, statement guard, axiom parser, or replacement checker. It delegates prepare, environment, check, finalize, and gate to the frozen verifier.

| Component | Immutable identity |
|---|---|
| Verifier in owner repository | e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8 |
| Frozen verify.py SHA-256 | dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c |
| Frozen lake-log.py SHA-256 | 5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac |
| Official checker in owner repository | e191f84ed55c2358d609a1160837cbc1397e06bd |
| formal-conjectures build input | 9097e2f90e66d2f6244209cb1c07f7120d17ec53 |
| Mathlib | 0df444a360eaa60ab8c11dca51a86af692955474 |
| Lean toolchain | leanprover/lean4:v4.33.1 |
| Elan bootstrap commit | 3cc76985a1becb3c03cd65c1c5007e6f186ae474 |
| Elan bootstrap script SHA-256 | a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53 |

All project checkouts and GitHub operations target **tharunekam/open-math-agents**. The old verifier's checker-repository routing constant is overridden to that owner repository exactly as in the accepted Erdős 386 adapter; no checker bytes or toolchain pins change. Explicitly pinned public compiler/library dependencies remain build inputs permitted by CURRENT_USER_SCOPE.

Current-main checker sources were read at commit 5654aa150b2a634d075cb3e02370158421d22ce3. All three hashes exactly match the accepted official checker:

| Official file | SHA-256 |
|---|---|
| tools/check.sh | 566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6 |
| tools/lint.py | 6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee |
| tools/oma_audit.lean | a02f308e18dd140361e4a3f32d2f115dea2b9bcc8d699811cf9dcb8da32b506c |

The target parent reduction exists at both the checker pin and observed main, with identical blob 9563861c5338558bef8a9c225fdb885f276fcfc4 and SHA-256 2897ed8bd9499c03913d59a6a0be6cedf5dccac8bcf57de655d3a0528a53ea84.

The existing w08 helper workflow checks generic helper batches, without the official catalog checker. The generic exact-target workflow is tied to the occupied w10 branch. This proposal reuses the accepted exact-target implementation in the owned w08 lane while leaving both existing lanes untouched.

## 2. Separate source S from workflow W

**S is the proof-only candidate commit. W is the separate worker commit containing the request and verification adapter.**

The accepted Erdős 386 wrapper derived source from the workflow event. Copying that binding would verify an infrastructure-bearing worker head. This adapter instead validates the request at W and checks out S separately.

| Runner directory | Content | Required identity |
|---|---|---|
| owner/ | Request, w08 wrapper, workflow | Event W on research/math-fleet/w08 |
| control/ | Existing verifier and logger | e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8 |
| checker/ | Official tools and problem metadata | e191f84ed55c2358d609a1160837cbc1397e06bd |
| source/ | Submitted proof | S = d1ce5feac691bc05027cac9f436f42ef19c527b9 |
| fc/ | Mathematical build environment | Fixed FC, Mathlib, and toolchain above |

The wrapper accepts only the owner repository, the w08 branch, a push event, a regular request blob, the fixed exact target, and the frozen request schema. A non-forced, non-deleted push must have the event's prior head as its first parent. The workflow fetches two commits of owner history.

The frozen verifier independently checks the proof SHA-256, Git blob, regular-file mode 100644, source checkout HEAD S, parent reduction, official checker files, catalog FC pin, compiler, and every dependency revision.

The run's head_sha, GITHUB_SHA, and provenance workflow_commit are **W**. The request source_commit, coordinator artifact.head_sha, and official_local.head_sha are **S**. Do not put W in the mathematical artifact fields.

## 3. Exact request and files to publish

The filled request.json names S. Reproduce it from the workspace root with:

    python3 a343387_verification/write_request.py \
      --source-commit d1ce5feac691bc05027cac9f436f42ef19c527b9

The generator validates against the actual frozen schema and checks the independently reviewed proof hash. It performs no network access, Lean invocation, or Git write.

- Request SHA-256: 1004622e4eb3070999c4e924346b3fd4a936640478d7e96e87b24650057d2534.
- Verification key: 316998bf96179125abd38fa66f336045b4704c1e4328a21806bbe4d58f6d3257.
- Request purpose: proof_verification.
- Request ID: w08-a343387-finite-d1ce5feac691bc05027cac9f436f42ef19c527b9.

The key binds proof bytes/path and verification pins rather than the request label or source commit. Still require the actual source commit S to match throughout the evidence and submission.

After independent wrapper/workflow review, the controller can create **one** expected-head-protected commit W on its owned worker branch with this allowlist:

| Local file | Repository destination |
|---|---|
| proposed/math-fleet-w08-a343387-verify.yml | .github/workflows/math-fleet-w08-a343387-verify.yml |
| proposed/verify_request.py | research/math-fleet/workers/w08/a343387-verifier/verify_request.py |
| request.json | research/math-fleet/workers/w08/a343387-verifier/request.json |

Preserve existing worker files. The push triggers verification; no workflow-dispatch input is required. None of these infrastructure files belongs in the proof-only catalog PR.

The workflow preserves pinned Actions revisions, read-only contents permission, disabled credential persistence, LEAN_NUM_THREADS=1, a bounded 95-minute job, 20-minute dependency setup, official 20-minute import and 30-minute proof limits, complete failure evidence upload, and cache saving only before submitted proof execution. It uses the existing shared concurrency group math-fleet-verify with queue: max and cancel-in-progress: false, preserving the established verification resource boundary.

## 4. Expected official behavior and acceptance evidence

The actual official command remains:

    bash tools/check.sh proofs/oeis-a343387.R1.H1.lean <absolute-evidence-directory>/verdict.json

Expected lint metadata:

| Field | Value |
|---|---|
| type | step |
| problem | oeis-a343387.R1.H1 |
| theorem | OMA.solution |
| imports | OMAReductions.R_oeis_a343387_R1 |
| target | OMA.R_oeis_a343387_R1.H1 |
| prerequisite | reductions/oeis-a343387.R1.lean |
| needsReduction | oeis-a343387.R1 |

The official guard must be exactly:

    example : _root_.OMA.R_oeis_a343387_R1.H1 := _root_.OMA.solution

There is no skipped-answer-axiom clause. The compiled submission must equal the proof bytes plus the official guard and:

    #print axioms OMA.solution

Require actual successful import and proof invocations, official checker exit zero, verdict accepted, and final result status accepted with guard_bytes_verified true. The full proof log must contain exactly one complete theorem-axiom report. Its actual axiom set must be a subset of propext, Classical.choice, and Quot.sound. Do not assume the exact list in advance; sorryAx and all other axioms are forbidden.

Retrieve the complete artifact: request.json, validation.json, provenance.json, environment.json, source.lean, lint.json, lint-exit.json, build-invocation.json, build.log, proof-invocation.json, proof.log, compiled-submission.lean, guard.lean, axioms.json, checker-exit.json, verdict.json, result.json, and SHA256SUMS. Preserve actual failure diagnostics if any stage fails.

Cross-bind these relationships:

1. Successful run URL and workflow event head W.
2. Actual workflow and owner-adapter hashes in validation.
3. Request hash and verification key above.
4. Source commit S and proof hash/blob.
5. Frozen verifier and official checker hashes.
6. Actual dependency revisions and compiler versions.
7. Full source-plus-guard bytes, invocation exits, official exit, verdict, and transitive axiom report.

Local lint and arithmetic review are preflight evidence. Neither substitutes for the hosted run.

## 5. Coordinator records and publication

The exact shape is in evidence.template.json. Null runtime-result fields deliberately keep it ineligible until the actual verification finishes.

After auditing a successful artifact, supply:

- Artifact: exact_target_proof, exact target, canonical path, proof SHA-256, and **head S**.
- Kernel evidence: matching proof hash; actual exit_code 0, statement_guard true, sorry_ax false, actual allowed axiom list, and immutable report reference.
- Official-local evidence: verdict accepted, same proof hash and **head S**, checker revision e191f84ed55c2358d609a1160837cbc1397e06bd, and immutable official report reference.
- Independent review: verdict pass, exact proof hash, the actual independent reviewer (not owner w08), and immutable review reference.

Record kernel_checked and official_checked through fresh original-coordinator plans, proposal verification, expected-head CAS, and readback. Retain the current w08/run/generation/target fences. Recording evidence does not acquire ownership.

Before publication, recheck exact-target availability and prerequisites. Use authorize_publish with a new nonce of at least sixteen characters. Its durable intent binds the same proof/head and canonical branch, expiring no later than the lease or ten minutes. Perform fresh exact-branch/PR lookup and ownership checks before publication.

Create the catalog branch pointing to **S**, then open the PR whose only change is the canonical proof. Any added commit changes the head: keep S, or reverify and refresh all bound evidence. Record the actual submission with the same nonce. The current working control snapshot routes upstream_repository to tharunekam/open-math-agents; historical other-repository references in the old protocol grant no authority.

Prepublication success establishes official_checked. Acceptance requires observed same-repository submitted-head checks, merge, matching proof bytes, and observe_acceptance. Acceptance of this finite leaf does not close its parent conjecture.

## 6. Reference provenance and limits

reference/SOURCES.json records exact inspected repository blobs and hashes. The accepted owner wrapper/workflow come from commit 6241d16736a11fba205175f4c8fc59e253c7c576, with hashes matching the accepted run's validation artifact.

The original coordinator at control commit 3ab656a2cd1d5eeeaa2314c59de2771f56d8b6c4 is blob 065eb9ba371c29a2939d478e430c22b78ea36a1b, SHA-256 d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0. The scope file was read at that same commit after one transient read failure. It permits pinned public build inputs while restricting project operations to the owner repository.

This package contains a route adaptation and a validated request, not a Lean acceptance claim. Runtime fields stay unfilled until hosted evidence is observed. Neither the finite-cover certificate nor the twenty-seven-helper bundle was modified.
