# Inactive H3 actual-fork replay packet

Session: `sess-20261211-2304-n2xr`.

This packet is preparation only. Do not activate it or post its PR draft until the initial H3 stock check accepts, publishing ownership is recorded, and the actual one-file submission commit exists. The initial run was launched by the root session at evidence commit `01f61a3ec7760ca9c152e8256fcc4c68662c863b`. This packet does not claim its result.

## Contents and activation boundary

`erdos1052-prime257-publication.yml` is the proposed replacement for `.github/workflows/erdos1052-prime257-n2xr.yml`. It remains outside the workflows directory and cannot run from this location. On activation it calls the separate `publication-draft/check-publication-replay.py`; the original `check.py` remains available.

The replay driver uses `Path(__file__).resolve().parents[5]` to resolve the evidence repository root. It reads the existing manifest at `verification/erdos1052/session-n2xr/prime257-h3/candidate-manifest.json`. The workflow's sparse evidence checkout includes both this directory and `lemmas/E1052Prime257N2xr`.

`replay-manifest-fields.template.json` contains the three additional fields. Its placeholders intentionally fail validation. Replace them with the actual immutable fork commit and tree; merge the fields into the current manifest without dropping its source, prerequisite, original-file or toolchain bindings. The repository is fixed to `tharunekam/open-math-agents`.

The active workflow, original driver, manifest and candidate were untouched during preparation. Their before/after hashes are in `active-files-preserved.json`. This packet contains no proof copy, workflow activation, shared-branch mutation, dispatch or PR creation. A separate agent owns the sibling `publication-priority/` audit.

## Required replay bindings

The fork checkout must be the manifest's actual `submission_commit`, fetched at depth two. Its sole parent must equal `upstream_base`; its tree must equal `expected_clean_tree`. The canonical base must lack this target proof, and the complete tree diff must consist of exactly one added regular proof file at the registered path.

The source Git blob, SHA-256, byte count and complete bytes must agree among the fork commit, worktree, evidence candidate and archived submission. The checker materializes the proof from the fork commit and does not create a replacement commit in replay mode.

The entire `tools` tree and catalog blob must equal the canonical parent's objects. The tracked tools/catalog worktree is compared to that parent. Individual checker, lint, checkout, guard and stager files retain the existing before/after byte checks. The driver repeats the live commit, sole-parent, tree, complete diff, source and artifact bindings before and after the stock checker, and requires both snapshots to match.

The final receipt records the actual fork commit and tree. Acceptance still requires exit zero, `accepted`, polarity `proof`, the exact target and path, and all normal stock gates. Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, the 160-minute job limit, 12-GiB swap allocation, prebuild fallback and full artifact capture are unchanged.

## Bounded validation

`path-adaptation-review.json` records exact allowlisted text changes from the independently reviewed E64 replay packet. The YAML, driver and embedded Python blocks parse. The driver root and sparse checkout paths resolve correctly.

The functions `digest`, `run`, `git_text`, `submission_snapshot` and `trusted_snapshot` are AST-identical to the reviewed E64 replay driver. The complete AST subset executed by its earlier 13-case Git binding suite is identical as well. Copies of the historical receipt and independent review are included with their original hashes. Those tests were not rerun and do not establish H3 Lean acceptance.

The original H3 initial-mode staging is AST-identical to the draft's non-replay branch and common continuation. All six stock command calls and the three final acceptance assertions match the active H3 driver. Evidence checkout, pinned Formal Conjectures checkout, Lean/cache installation, swap, checksum inventory and artifact upload steps match the active H3 workflow exactly. The three patch files make the adaptation and proposed activation reviewable.

## Root activation and publication sequence

1. Authenticate the initial accepted stock artifact for the final candidate bytes and record publishing ownership in the shared ledger.
2. Refresh canonical base, exact prerequisite identity and publication priority. Create the actual proof-only fork commit directly over that base, and record its real commit and tree IDs.
3. Review this packet, install the proposed workflow at its active path, and update all replay manifest fields together in one evidence checkpoint. Retain this driver's directory depth or deliberately re-review its root resolution.
4. Run the actual-fork replay and authenticate the complete artifact. Require the accepted receipt's tested commit/tree to match the intended PR head/tree and verify no source or canonical-tool drift.
5. Refresh exact-path duplicate and earliest-submission status immediately before filing. Complete every pending item in `pr-body-draft.md`, remove its draft banner only after the gates pass, and then submit the one-file batch.

The candidate source binding currently prepared for replay is 513219 bytes, SHA-256 `e71cfa755d362e278209908737b4e7b0f898c4578082cd1e188545a8e541ce66`, Git blob `eec33e8d4a11b916da9e65d0aeae141d4a0f6e8f`. The mathematical certificate, theorem and author attributions are unchanged except for the explicitly recorded scoped wrapper-depth option and four comment opener fixes. If the source changes, these bindings and both required acceptance runs must be refreshed.
