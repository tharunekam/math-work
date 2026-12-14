# Current gate revision: two diagnosed tactic cleanups

Session sess-20261214-0559-qx4d. Actual runs49231097411 and49231965647 failed on separate strict lint diagnostics in the core. The first repair replaces unnecessary tactic focus; the second removes only redundant norm_num after push_cast. Complete failed logs/receipts are archived under ../runs/. The current core is frozen at720d41473dfb3e4cb1957a5063a2225afa1d1a35. Current source/hash changes are in retry2-pin-review.json. Earlier review/preflight JSON files describe their explicitly pinned historical packets. The gate, signatures, axiom rules, kernel targets, resource limits and warnings-as-errors policy are unchanged. Actual third-run Lean acceptance remains pending.

## Original design notes (historical initial packet)

# Inert verification packet: second three-donor slice

Session: sess-20261214-0559-qx4d.

This directory prepares verification of the original R4.H2 parameter slice q = 3, j = 2. The verifier has not been run by this preparation commit. No proof, stock acceptance, upstream submission, or root-conjecture completion is asserted.

## Sources and genuine imports

The driver and request bind the three actual modules to immutable working-repository commits:

| Module | Source commit | SHA-256 |
| --- | --- | --- |
| DonorThreeSecondCoreQx4d | 4c848aaabe2dcb48eb73ed59216d8d699a396709 | 2bde638fea485da40e25e1d33f3cc5f3f7cab43015d1d1066a07cb5e5cef0e84 |
| DonorThreeFirst7759 | 32355c44716fb294c5bd79569395b2b6380f1fbb | b005f1e31fdc197f6ea6f274bb15a89deec49cc759eecfeaab2f65796d50a02c |
| DonorThreeSecondApplicationQx4d | af34c647e90ce674b6eb7d4fadba6b76236b32f5 | d20b0c61b5c909c274a8c1703e85fa768250f824d6b2f9b2909a76bd1827e098 |

The independent literal type audit is taken unchanged from application commit af34c647e90ce674b6eb7d4fadba6b76236b32f5, path verification/erdos1052/session-qx4d/donor-three-second/source-review/type-audit.lean, SHA-256 3b6f84db061eff2ee8701c1f17e6e6fda7b60896a40ad667fb3417fd3b0e9952. It specializes the whole canonical H2 statement only at q = 3, j = 2.

Canonical source is c73ac2880df97f53198524ada47b44565d33a98e; FormalConjectures is 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib is 0df444a360eaa60ab8c11dca51a86af692955474. Lean is the official 4.33.1 Linux archive, SHA-256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

The accepted 7759 verification commands, workflow, manifest, exact two canonical modules, original source, and compiler settings are retained as pinned provenance. The new runner uses the unchanged canonical oma_stage.lean with --git and a complete lake build of both original canonical roots. It does not slice sources, replace proofs, or manufacture a smaller canonical interface.

## Gate order and scope

1. Check Git heads, tracked source bytes, Git blobs, all nine dependency revisions and clean tracked package sources, the catalog, original configuration, and official Lean runtime identities.
2. Create a fresh target stage and retain exact copies of all inputs. Compile the standalone Mathlib-only core synchronously with warnings as errors, then run its independent target-module kernel check before any canonical staging/build.
3. Stage both complete canonical modules with the original canonical tool, preserve every generated source, and build the genuine dependencies.
4. Compile and independently kernel-check frozen DonorThreeFirst7759 and the new application. The already-checked core is not compiled or replayed again.
5. Strictly compile and independently kernel-check the unchanged literal type audit as TypeAuditQx4d. Exactly two information messages must identify the registered_slice type witness and its standard-only axiom report.
6. Run all eight named axiom reports in exact order and reject unexpected names, duplicate reports, duplicate axioms, and every axiom outside propext, Classical.choice, Quot.sound.
7. Recheck all input/runtime/package/staged-source identities and actual recorded objects, preserve the native archive, and emit a full final receipt.

Kernel mode is each_target_module_over_genuine_imports: the actual command is leanchecker -v MODULE, without --fresh. This is an independent replay of each of the four target modules over genuine pinned imports. It does not claim to recheck every imported declaration. stock_verdict remains null in every outcome.

## Failure evidence and object preservation

Every invoked command records argv, cwd, timing, actual exit status, stdout/stderr paths and byte/SHA-256 identities. A timeout kills the entire process group with SIGKILL and is always failure, even if an exit code happens to be zero. Process-launch failures and interrupted processes also produce failed command records.

The finalizer checks before/after identities and retains all actual native parts found for the four target modules and built canonical/ FormalConjectures modules. Partial objects after failure are distinguished explicitly. The compressed archive records its exact bytes, hash, and member count; its digest is not asserted to have been independently downloaded or authenticated merely because the workflow reports it.

Final job logs contain QX4D_DONOR_TEXT_BINDINGS, a complete QX4D_DONOR_RECEIPT_JSON_BEGIN/END block, and byte-bound TYPE_AUDIT and NAMED_AXIOMS blocks when those streams exist. Missing/unreached audits are marked MISSING. These markers are emitted on verifier failure as well as success.

The official installation/cache log and all verifier results are uploaded even when verification fails. The verifier step also runs after setup failure so that missing or wrong inputs fail visibly where possible. Failures before the Python process can start, hard runner loss, or externally imposed termination can prevent finalization; absence of a final successful receipt is never acceptance.

## Inert preparation and activation

prepared-workflow.yml is deliberately outside .github/workflows, and only request.template.json is present. This commit does not dispatch Actions or change shared ownership.

After source review, root can copy prepared-workflow.yml byte-for-byte to .github/workflows/e1052-donor-three-second-qx4d.yml and copy request.template.json byte-for-byte to request.json in this directory. The prepared workflow binds the activated committed request and driver to the actual GITHUB_SHA; it also verifies that the active workflow bytes equal the reviewed prepared workflow. No workflow_dispatch trigger is provided.

Invocation from the prepared workspace is:

```sh
python3 -I -u evidence/verification/erdos1052/session-qx4d/donor-three-second/gate/verify.py
```

The source candidate remains pending until the actual strict compilations, kernel checks, literal signature audit, axiom audit, and final identities all pass.

## Attribution

The genuine T-preserving R4 reduction and Graham argument are due to @lettucrisp, retaining @saientropy, @adammcarter, and @Dugongue. The earlier exact first-three-donor transport and accepted verification are due to session sess-20261211-2243-7759. This packet records their unchanged provenance and the new sess-20261214-0559-qx4d second-slice work.
