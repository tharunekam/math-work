# Outer61 actual-fork replay draft — inactive

Session: `sess-20261211-2304-n2xr`. The current Outer61 initial stock run is pending. This directory is preparation only: no submission fork was created, no replay was launched, and the active initial workflow, manifest and driver are unchanged.

## Files and immutable baseline

`erdos1052-outer61-n2xr-publication-draft.yml` is a proposed replacement for the dedicated active workflow only after initial acceptance and publication preparation. Its driver is `check-publication-replay.py` in this draft directory. `inactive-workflow-activation.patch` shows that later replacement without applying it.

The baseline is the actual-fork H3 workflow/driver at worker `a90eaf9eb355db41393119c7538172b518f79de0`, accepted run `48911553403`. The original sources, connector readbacks and accepted actual-fork receipt are preserved here. Baseline workflow Git blob is `54e73fcf365b6bec6b742355ea1a6d3bfe26d078`; baseline driver blob is `c028af2eafaa208f9745221ed1fdf8073aa0e196`.

Workflow changes consist only of the owned paths and target-specific display, job, branch, artifact and descriptive commit names. Reversing those substitutions restores the baseline bytes exactly. The driver differs only in its manifest path; `parents[5]` still resolves to the repository root. All five helper function ASTs are identical, including `submission_snapshot` and `trusted_snapshot`. Three workflow Python blocks and the driver parse. The original stock commands, limits, fallback, receipt and archive handling are unchanged.

## Manifest requirements

`replay-manifest.template.json` is intentionally invalid until actual evidence replaces every placeholder. `replay-manifest.schema.json` requires a fresh canonical base, all three replay fields together, the exact source hash/blob/size and target, initial accepted receipt/artifact bindings, and the actual canonical observation. Schema checks confirm the unfilled template is rejected. The schema is a local preparation aid; no new checker policy is introduced. A schema-valid object alone does not establish mathematical acceptance, freshness or Git provenance.

The required replay fields are `submission_repository`, `submission_commit`, and `expected_clean_tree`. The repository must be `tharunekam/open-math-agents`. The baseline retains its initial-mode fallback when no replay fields are supplied, so publication activation must use the complete replay manifest and confirm that the final receipt says `verification_mode: submission_replay` and tests the real fork commit. Missing or partial replay bindings are not a publication replay.

The fixed source identity currently corresponds to the pending candidate: 457496 bytes, SHA-256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978`, Git blob `89999144a3303ebbb0bb440a00663fa657407a03`, source checkpoint `46c480cb69b9f9e9f25e2e6d4659c3038ca9d212`. If the initial run rejects and the source changes, regenerate and review this template against the newly accepted bytes. Do not substitute a different source into the current fixed template.

## Required progression before activation

1. Authenticate the initial official accepted verdict, exit 0, exact statement guard, nonce and standard axiom report; preserve the full receipt and original artifact. Match its source bytes exactly to the candidate.
2. Take publication ownership through the shared ledger. Recheck the exact canonical target, signed/pending intake and relevant PRs. Fetch fresh canonical `main` and its prerequisite/tool identities. Confirm the exact proof is absent and that the prerequisite still matches the accepted source.
3. Create a proof-only fork commit whose sole parent is that fresh canonical base. Add only the verified required proof file. Read back the actual commit, tree, parent, proof blob/hash/size, regular-file mode and complete one-file diff.
4. Fill the replay manifest using those actual identities and the authenticated initial receipt/artifact. `fresh_base_observation.commit` must equal `upstream_base`; every evidence field must be backed by real records. Never reuse H3 or E64 fork IDs.
5. Review the concrete filled manifest and actual Git readbacks, then activate the dedicated draft workflow and manifest together. The archived source, worker inputs and tested actual fork identities must agree.
6. Authenticate the complete real-fork stock result before publishing. A synthetic staging receipt cannot replace the real fork replay.

## Preserved strict replay checks

Both staging and the before/after driver binding require the actual fork commit, exact tree, sole canonical parent, proof absence at the parent, and exactly one added regular proof file. Committed, worktree, evidence and archived proof bytes must match the pinned hash, blob and byte count. The whole canonical tools tree and catalog remain unchanged, with the critical checker files independently bound before and after verification.

The canonical lint, exact Lean 4.33.1 distribution/pin, Formal Conjectures and Mathlib pins, `bash -x tools/check.sh` command, signature guard, axiom rules, source cap, timeout behavior and genuine-import-fault-only prebuild fallback are preserved. Complete raw command streams, manifest, source, verdict, receipt, runtime pins, tested identities and both submission-binding files are archived with a full member hash index. Artifact member counts must come from the actual archive, including any legitimate fallback outputs.

The Outer61 source has four imports. Later authentication must derive the generated guard insertion and audit positions from the actual source and trace, never reuse fixed H3 or E64 offsets.

No initial or replay acceptance, PR, merge or leaderboard credit is claimed by this draft.
