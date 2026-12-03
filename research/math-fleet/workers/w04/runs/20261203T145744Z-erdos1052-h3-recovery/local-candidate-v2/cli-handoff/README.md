# Manual publication handoff for the Erdős 1052 H3 recovery

**The unchanged stock checker accepted exact C2 in 8.44 seconds. Publication is disabled pending live authorization.** The qualified theorem guard and authenticated axiom report passed, the candidate compiler, stock checker and wrapper exited 0, and all 109 manifest entries matched before and after. The actual axioms were `propext`, `Classical.choice` and `Quot.sound`. The original proof and Git author are parker-spec’s. The earlier prerequisite fault on b839 is a separate run. The shipped activation template sets `enabled` to false and leaves its live intent and two priority reviews unset. [Completed hosted run, attempt 1](https://github.com/tharunekam/math-work/actions/runs/47148912164/attempts/1)

The independent reviewer verified exact C2, all 36 archived members and all 32 hashes listed in the terminal receipt. The immutable math-work checkpoint is `50e8d31cb57c8ad514c6210d381e5a6ddae3e028`. [Raw verdict](https://github.com/tharunekam/math-work/blob/50e8d31cb57c8ad514c6210d381e5a6ddae3e028/research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/hosted-result/raw/verdict.json) · [Terminal review](https://github.com/tharunekam/math-work/blob/50e8d31cb57c8ad514c6210d381e5a6ddae3e028/research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/hosted-result/raw/terminal-review.json) · [Independent review](https://github.com/tharunekam/math-work/blob/50e8d31cb57c8ad514c6210d381e5a6ddae3e028/research/math-fleet/workers/w04/runs/20261203T145744Z-erdos1052-h3-recovery/hosted-result/independent-terminal-review.json)

The matching raw verdict and terminal review are included under `accepted-receipts/`. Their SHA-256 values are `639468cbf8fb23753601ac7d3479e5c9a3009b29d5d55baf6f8ac8a13ed47fbd` and `813fb85f2200b03988d6bbccc1fa88839e428253444b0fbba052026d79494986`, respectively. The runner used verification-event commit `0b70b486a2bc9841788d944ed7bd33773e52141e` in math-work and the proof commit C2 in open-math-agents. GitHub artifact 15747873548 bound the downloaded ZIP to SHA-256 `c02192233b1bfa9c614947abdf9807654c9104ada5732933c0751b9b75bc5d89`. [Hosted run artifact](https://github.com/tharunekam/math-work/actions/runs/47148912164/artifacts/15747873548)

The user explicitly selected a create-only push to the owner’s fork and an upstream **[batch]** pull request. The current fleet guide normally uses signed site submission in live mode and a GitHub batch in shadow mode. The site reported live mode at 16:20:42 UTC on 3 December 2026. The explicit session instruction selects the GitHub route here. The public receipt queue remains relevant to filing priority. The CLI uses the current owner's ordinary GitHub CLI and Git transport. [Fleet guide at the reviewed revision](https://github.com/tharunekam/math-work/blob/9f7caf79231996efa633b5e07444abd144ac1006/FLEET_SETUP.md)

| Item | Pinned value |
|---|---|
| Commit | `c70e934a2b4605746b8c467079ff16b3a13d48e2` |
| Canonical parent | `fc3b32490b13830828225e2c908b8b77b3d5c074` |
| Root tree | `7d2d253bf4e22854f2b5e6bbaa1655dd55fd690a` |
| Single addition | `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3.lean` |
| Proof blob and bytes | `842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf`, 8,318 bytes |
| Source SHA-256 | `c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360` |
| Frozen 109-input SHA-256 | `f947f018ceee1d5fec9e302e8a4515376319ea640699b56106f03b39e6261e67` |
| Fork | `tharunekam/open-math-agents` |
| Create-only branch | `math-fleet/proof/8010eff7cd55a1bb017802c62de410e6bbd6e8c55dc51cd31bf792015cabd455` |
| Pull request base | `lefttosolve2/open-math-agents:main` |
| Original author | parker-spec, historical PR #108944 |

## Inspect or restore locally

Run the commands from the folder containing this README. The operator needs Python 3.9+, Git and a normal repository containing the canonical parent and its two immediate trees. A normal full clone of the submission fork with a current canonical remote can supply the rest of the parent’s object closure for transport. Set `FORK_CLONE` to that clone. The following operations inspect packet pins and restore objects locally. Restoration preserves all existing refs and the worktree. If the parent is missing, use the normal public canonical repository to fetch this exact parent into the operator’s clone first.

```bash
set -euo pipefail
: "${FORK_CLONE:?existing owner fork clone}"
python3 -B publish.py inspect
python3 -B packet/restore_candidate.py "$FORK_CLONE"
```

The original preparation manifest under `packet/` records the pre-check state as historical provenance. The current result is in `accepted-receipts/`. The restore helper is pinned inside the packet manifest. It recreates the identical commit, proof blob, root and proofs trees. It validates the one-file addition and existing base. The independent offline smoke receipt is in `self-test.json`.

## From accepted stock result to a batch PR

1. The raw hosted stock verdict, its terminal review, the independent receipt audit and the supporting trace and manifests have been archived. The three per-file URLs above were independently read back at the immutable archive commit. The downloaded bytes, SHA-256 digests and Git blob identities match. See `accepted-receipts/archive-readback.json`.
2. Through the existing coordinator record `official_checked` for C2 and the exact source, including independent reviewer, kernel evidence and official evidence. Under the active W04 worker generation 10 and target generation 1, obtain and read back an unexpired C2 publish intent. The handoff creates no coordinator transitions.
3. Copy `activation.template.json` to a private working file outside this package and set `enabled` to true and supply the current `publish_nonce`. Preserve the two immutable URLs, verified terminal SHA-256 and accepted result already present. These two URLs refer to archived raw JSON files; the helper retrieves their exact bytes through the owner’s existing GitHub CLI session.
4. Immediately before **each** remote mutation, the active W04 owner records its publication-time audit under `priority_review.push` or `priority_review.open-pr` in that private file. The object fields are `target`, `head_sha`, `nonce`, `canonical_tip`, `checked_at` (UTC ISO timestamp), `evidence_ref` (location of the actual scan), and four boolean results `canonical_target_ancestors_clear`, `prerequisites_merged`, `site_filing_clear`, `all_author_pr_overlap_clear`. Set them true solely after examining the current upstream target and ancestor proofs, the six prerequisite identities, filed/receipt priority and complete all-author overlap across exact, ancestor and relevant descendant paths. Existing open multi-file batches require their changed paths, even when the PR title omits the target. The saved owner-filtered site sample in `source-review/site-read.json` has historical context only. The filing review must cover all authors and distinguish an earlier eligible filing from the filed-early historical PR #108944. Record the current main SHA used by that scan. An incomplete scan holds the action. The separate PR-phase scan follows the fork write. This is an audit supplied by the active owner; the CLI independently re-reads control, current canonical main, the fork branch and all-state PRs. New owner generations require a newly bound handoff.
5. Under the owner’s authorized GitHub CLI session, preview the credited body and compare it with the current independent review. The checker requires the actual C2, parent, tree, source, stock checker, authenticated statement guard, compiler/checker exits, allowed actual axioms and complete 109-input digest before and after. Confirm the fresh source of the terminal digest independently from the downloaded bytes.

```bash
: "${ACTIVATION:?path to the completed private configuration}"
python3 -B publish.py body --activation "$ACTIVATION"
python3 -B publish.py reconcile --repo "$FORK_CLONE"
python3 -B publish.py push --activation "$ACTIVATION" --repo "$FORK_CLONE"
```

An empty expected value in the Git lease makes the single fork ref create-only. An identical existing ref is verified and reused. No unrelated tag is pushed. If any write times out, run the read-only reconciliation command once and inspect the result before deciding how to proceed. Previous closed/merged PRs, other branch heads or unexpected open submissions require owner reconciliation.

After the post-push filing audit is current and the authorization still valid, the command below opens the upstream PR with the verified credited body. It re-reads the fork, PR identity, actual head, author, base, PR body and the single added path/blob after creation.

```bash
python3 -B publish.py open-pr --activation "$ACTIVATION" --repo "$FORK_CLONE"
```

The active W04 owner records the returned URL and C2 head through the normal coordinator submission reconciliation. A merged canonical file and the upstream per-file verdict provide subsequent evidence of landing. The approved user route requires neither a signed site submission nor a publisher-ready marker. The CLI handoff is usable without changes to the general publisher. [Original proof and author](https://github.com/lefttosolve2/open-math-agents/pull/108944)
