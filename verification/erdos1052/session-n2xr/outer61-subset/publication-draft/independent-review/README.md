# Outer61 inactive actual-fork replay draft: independent review

Status: PASS_INERT_ACTUAL_FORK_DRAFT_INITIAL_ACCEPTANCE_PENDING.

Session: sess-20261211-2304-n2xr. Reviewer: submission_review.

All 16 indexed draft files were independently rehashed, including their byte counts, SHA256 and Git blobs; the inventory itself is the seventeenth file. The accepted H3 actual-fork workflow and driver were independently fetched from worker a90eaf9eb355db41393119c7538172b518f79de0. The preserved baseline receipt is byte-identical to the previously authenticated accepted run 48911553403 receipt and explicitly uses submission_replay mode.

The Outer61 workflow differs only through the documented owned paths and names. Its entire bytes are reproduced by those substitutions. The driver changes only the manifest path: the complete normalized AST, all five helper functions and all 33 assertions are identical. Its parents[5] root resolution is correct for publication-draft/check-publication-replay.py. All three embedded workflow Python blocks parse.

The proposed workflow is 9794 bytes, SHA256 279f727e4d29a3bad783fcc0425f81eb0a941a01506ac4c1c6f8a8bb9d919d74, Git blob 77da804a472f511460894724f0505a49cb0efe31. The driver is 9417 bytes, SHA256 f7929c231a40f7de7e6f51f8e0eb9c43a6b165871f53f345b6a3b47fb5428ac4, Git blob 6860ed0107c947b0bd159e51b76d546fcb5a81bf.

## Preserved real-fork checks

The staging and before/after driver checks require the real fork commit and tree, its sole canonical parent, absence of the exact proof at that parent, and exactly one added regular 100644 proof file. Committed, worktree, evidence and archived source bytes must match the frozen source hash/blob/size. The full tools tree and catalog remain identical to the canonical parent; trusted input bytes and before/after submission bindings must also match. The receipt binds the real tested commit/tree and explicitly records submission_replay mode.

Canonical stock command, compiler/toolchain pins, exact target/guard/axiom checks, official accepted exit-zero requirement, genuine import-fault-only fallback, full raw command streams, source/manifest/verdict/receipt archiving and member indexing remain unchanged. The four-import Outer61 source must receive dynamically reconstructed guard/nonce/axiom checking in the later actual replay review.

## Template and limits

The 3717-byte template preserves all fixed source and provenance fields from the current initial manifest. It has no real fork or future canonical identities filled in. The 5100-byte JSON Schema is structurally valid and rejects the unfilled template with 14 validation errors. It requires all three replay fields together, exact source constants, initial receipt/artifact references and a fresh canonical observation. UTC timestamps with fractional seconds or explicit +00:00 pass the observation field's validator; placeholders and non-UTC offsets fail.

The schema is a preparation aid. It does not authenticate metadata or enforce equality between fresh_base_observation.commit and upstream_base; those require concrete preflight evidence and a direct equality check. The unchanged driver validates the actual fork and stock result but does not independently authenticate the template's initial_stock_acceptance/fresh_base_observation metadata. Those fields must be backed by the real accepted initial receipt/artifact and a fresh direct observation before activation.

The baseline retains an initial-mode fallback when all three replay fields are absent. Partial replay fields are rejected. Publication must use complete real-fork bindings and an authenticated final receipt that explicitly says submission_replay; a synthetic staging receipt cannot substitute for that result.

The active initial workflow, driver, manifest and mathematical source were directly rehashed and remain unchanged. No initial acceptance, actual fork creation, replay activation, PR, merge or remote change is claimed. If the pending initial check requires a source revision, regenerate and review this fixed-source draft.

independent-review.json is the full decision, independent-baseline.json preserves independent immutable baseline readbacks, and review-replay-draft.py records the local non-executing checks. SHA256SUMS.json inventories this frozen review packet.
