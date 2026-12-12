# Full D1 shard verification: harness assessment

Status: design assessment only. No new workflow has been created or activated. The exact path `.github/workflows/erdos128-full-shards-session-82f0.yml` was claimed in the live E128 ledger at commit `576ab5416774630dbd0a15ccd1a02a686c2033a4`. This remains the existing mask24574 alternate-heavy support scope, with no registered-target completion or stock-format claim.

## Feasibility and the required adaptation

The existing `harness/run.py` can verify each independent shard without changing its proof gates. A shard request supplies a topologically ordered immutable module list, independently bound contract, exact data inputs and named theorem coverage. The runner checks the pinned compiler/package closure, obtains source bytes with immutable `git show`, verifies every source binding, and then strictly compiles and freshly kernel-checks every source module and its independent contract. The named-axiom process imports the resulting objects afresh. These are the same mechanisms that accepted the generic Certificate/Tree and conditional leaf endpoint.

The current runner is not an imported-object assembly driver: it creates a fresh object directory and compiles every requested module. A separate, small assembly driver is needed to admit only exact shard objects whose source, runtime, request, successful receipt and hashes have been validated. Preserve the existing runner/workflow and isolate this addition under the owned verification packet. The final driver should reuse the existing raw-byte Recorder and binding functions, with unchanged compiler flags, kernel checks and axiom policy.

## Frozen plan and source coverage

Before a large matrix is considered, the actual baseline/c8 full-threshold sample must pass its strict, fresh-kernel, exact-type and axiom gates. Record sample source/object sizes and command times; choose the shard count from those measurements. Sixteen shards is an initial scheduling proposal, not a tested capacity assertion.

A frozen plan must bind the source commit, original full2/5 packet hash, complete leaf/path manifest, exact generic dependency closure, every generated source blob/SHA256/byte length, and each shard's immutable request. Require exact coverage of all 1,694 distinct leaf IDs with no missing or duplicate leaf, and preserve every signed ancestor path. The final assembly source and literal full-D1 contract also need immutable bindings. The independent final contract must supply no additional core hypothesis; unlike the accepted generic bridge, it must express the actual donor conclusion.

## Shard jobs and artifacts

Each shard can use the unchanged strict runner on its own generic dependency closure, assigned leaf modules and independent contract. Pin one control commit/source plan and preserve contents:read plus persist-credentials:false. Use separate receipt and object artifacts. The receipt artifact contains the original command/stdout/stderr records, source/request/runtime bindings, module and object hashes, literal contract, named axiom output and actual verdict. The object artifact contains only the required checked objects plus their exact manifest.

Do not rewrite the original all-output hash index to pretend excluded objects were in the receipt ZIP. Preserve that full produced-file manifest as provenance, and add a separate receipt-package index covering exactly the files delivered in the small receipt artifact. Object-package integrity has its own explicit index. This keeps independent auditing possible without downloading large object archives into the nearly full local workspace.

The current runner deliberately uses the common contract name `E128Expected82f0` and audit name `E128AxiomAudit82f0`. Different shards can therefore produce different objects with those same module names. They are shard-local evidence and must not be merged into the final import directory. The final loader must accept an explicit allowlist of leaf/shared-dependency module names, exclude the shard-local contract/audit modules, and reject all unexpected or shadowing objects. The final independently compiled contract receives its own fresh reserved module path.

Shared generic objects require a deterministic policy. A straightforward first design recompiles the small shared closure in each unchanged shard runner, then requires all copies of a shared module to have identical object hashes. Select a canonical copy only after that equality check. Any disagreement is a failed binding check to investigate, not a reason to silently select or overwrite an object. A tiny two-shard integration preflight can test this invariant before the full matrix.

## Final assembly and acceptance

The dependent job must enumerate the exact planned shard set and require each source-bound shard receipt to pass. Check run/control/source/request identity, prepared pins, successful strict/kernel/axiom stages, source hashes and every object hash before copying a whitelisted object. No artifact filename, workflow success flag or unchecked cache substitutes for this chain.

Compile the frozen assembly modules strictly against those exact objects. Run fresh kernel checks on the assembly and independent full-D1 contract and perform a fresh named-axiom audit of the actual endpoint. The per-leaf kernel checks are reused only through byte-identical, source-bound object identities and the exact shared dependency closure. Preserve a final manifest linking every imported object to its shard receipt and its own hash. A failed shard, missing leaf, differing shared dependency, incomplete final compile, failed independent type, unexpected axiom or interrupted job prevents acceptance.

This would establish a modular math-work D1 support theorem if every required gate passes. It would not establish compliance with the single-file 524,288-byte stock cap, the stock submission compiler budget, or the larger registered 16-vertex theorem. Those remain separate gates. The existing numerical/compact encoding work remains useful and unchanged.
