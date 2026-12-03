# Publisher handoff for the perfect-matching complement case

Suggested title

`[batch] Edge-color complements of perfect matchings`

The credit account is `tharunekam`. The candidate supplies one file, `proofs/arxiv-1810.06660.R2.H1.R1.H2.R2.H1.lean`, and one theorem, `OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R2.H1`. It covers all positive even degrees. The sibling H2 in the same parent retains the remaining dense graphs with at least two nonneighbors per vertex. The immediate prerequisite is the already merged `reductions/arxiv-1810.06660.R2.H1.R1.H2.R2.lean`, blob `e4e4172499e11ede38483b2649065dd890c3f035`. Ancestor R2 supplies the existing multipartite coloring theorem at blob `e638e6b20bdf9e9e563fd26f08dc4c517a97bae7`. [Parent PR](https://github.com/lefttosolve2/open-math-agents/pull/175685) · [Source and mathematical review](APPLICATION_REVIEW.md)

The reviewed clean candidate is `1763e916a6f0d7aacf421a2910b292415802612e` with parent `a863f1f4d19cd28d108a7c9d19934c556da2caff`. Its one added proof is 1,499 bytes, Git blob `f4634d98c1ca70c1bcef960c9d8a8cc34bf70e0b`, SHA-256 `19b58353865812b97aa4b06943b466c5e4b74fec00b3732b98870a60809a10f5`. Comparison of both declarations against the independently reviewed bridge and application found byte-identical theorem texts. [Checked candidate source](proofs/arxiv-1810.06660.R2.H1.R1.H2.R2.H1.lean)

The publisher handoff resides under `research/math-fleet/workers/w03/runs/20261203T0703Z-complete-target/graph` on the worker branch. The `proofs/` directory carries the one-file candidate and `prerequisites/` carries its canonical sources. At 07:43:59 UTC on December 3, the fleet heartbeat confirmed worker generation 5 and target generation 1. The public desk reported `queue_state_unavailable`. The separate public coordination claim names the exact target and owner. [Coordination comment](https://github.com/tharunekam/math-work/issues/1#issuecomment-7371241012) · [Fleet heartbeat](https://github.com/tharunekam/math-work/commit/25684ca0aba32db86032b06611b66e7334e7792a)

## Published repository instructions

> **Always submit upstream via `[batch]` PRs off latest `upstream/main` (`tools/oma.sh`):**

> Open the upstream batch from a Git or CLI session authenticated as `tharunekam`.

These instructions were read at `tharunekam/math-work` main `fb362540d3ec4e5f9f2559013801c1d26dea950c`. The current manual describes a worker-branch evidence handoff and a clean submission branch on `tharunekam/open-math-agents`. The original coordination planner derives its per-target branch as `math-fleet/proof/` followed by the target ID's SHA-256. A planner authorization for that name binds to that precise ref. Record the actual batch ref, commit, and upstream PR in the worker handoff. [Fleet manual, lines 21–41](https://github.com/tharunekam/math-work/blob/fb362540d3ec4e5f9f2559013801c1d26dea950c/FLEET_SETUP.md#L21-L41) · [Fleet manual, line 62](https://github.com/tharunekam/math-work/blob/fb362540d3ec4e5f9f2559013801c1d26dea950c/FLEET_SETUP.md#L62)

## Evidence and submission

1. Preserve the final one-file candidate, Git base and head, proof blob, SHA-256, and raw lint and official-checker receipts on `tharunekam/math-work` branch `research/math-fleet/w03`. `ApplyColoring.lean` is the development wrapper. The submission file contains the bridge and final theorem together and imports the canonical parent.
2. Run `python3 tools/lint.py proofs/arxiv-1810.06660.R2.H1.R1.H2.R2.H1.lean data/catalog.json` and `tools/check.sh proofs/arxiv-1810.06660.R2.H1.R1.H2.R2.H1.lean` in the established official environment. Bind the complete proof's accepted receipt and axiom list to the bytes and head actually checked. Put the resulting checked-head, digest, and audit in [PR_BODY.md](PR_BODY.md). Distinguish any later submission head explicitly.
3. Refresh canonical main, the authoritative filing-order query for the exact proof path, any open PR that already contains it, and the fleet/public claim records. Record the public desk lease in the PR body when available. The Dec 3 source audit at `a863f1f4d19cd28d108a7c9d19934c556da2caff` showed the exact path absent and no indexed open PR for this target. Filing order and lease ownership can change. [Filing-order query](https://lefttosolve.com/api/pending?view=earliest&paths=proofs/arxiv-1810.06660.R2.H1.R1.H2.R2.H1.lean&by=tharunekam)
4. From a clean batch branch based on current `lefttosolve2/open-math-agents:main`, compare the one-file diff and proof SHA-256 against the checked candidate. Submit via the established `tools/oma.sh` batch workflow to `tharunekam/open-math-agents` with base `lefttosolve2/open-math-agents:main`. An ambiguous write requires an exact remote-head readback and upstream PR lookup before another attempt. Record the resulting PR URL and branch SHA. When canonical main contains the accepted proof, record the merge commit and path.

The complete candidate’s accepted checker receipt, upstream PR, and merge are pending in this draft.
