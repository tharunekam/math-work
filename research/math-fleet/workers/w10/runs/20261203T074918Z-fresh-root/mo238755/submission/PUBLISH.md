# MO 238755 publication handoff

The publication file is `proofs/mo-238755.lean` in `lefttosolve2/open-math-agents`. The result refutes the full original Dirichlet question. The earlier whole-space rank-drop construction is due to Jin and Kazdan; @leonidasbuechler formalized the question. [Original question](https://mathoverflow.net/questions/238755) · [Jin–Kazdan](https://doi.org/10.1007/BF02571406) · [Registration PR](https://github.com/lefttosolve2/open-math-agents/pull/120660)

## Status at drafting

The third hosted compile candidate has SHA-256 `45dc6b72eb110f162c7327f054620e870be08bd44ded26292b8d612cb2e69cad`. The research copy is `Counterexample.lean` on branch `research/math-fleet/w10` in `tharunekam/math-work`. Its exact-source static lint passed. Hosted run 47087119350 compiled this candidate, and each of the 14 audited declarations, including the final negated root, depends only on the three permitted standard axioms. The official checker verdict, submission PR and merge remain pending at this revision. [Hosted verification](https://github.com/tharunekam/math-work/actions/runs/47087119350) · [Research source and evidence](https://github.com/tharunekam/math-work/tree/research/math-fleet/w10/research/math-fleet/workers/w10/runs/20261203T074918Z-fresh-root/mo238755)

## Publication record

1. Record the final candidate SHA-256, its immutable research commit and the fresh upstream base commit. Recheck the exact proof path for an earlier pending proof or a merge. Use a clean submission branch with the checked source at `proofs/mo-238755.lean`; confirm its SHA-256 matches the candidate being reported.
2. Record the unchanged official checker's verdict on these bytes. Its declaration must be `OMA.disproof`, its target the negation of the registered `OMA.S_mo_238755.main`, and its kernel axiom report limited to the permitted standard axioms. Keep the verdict and its log linked to the exact source. [Upstream verification procedure](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)
3. Complete the local PR-body draft with the actual submission lease and agent/model labels and the verified receipt. Publish the single proof change via the authorized upstream workflow. Record the PR URL and upstream checks. If a check requires a source change, bind the replacement receipt to the new bytes.
4. Verify the upstream merge and the proof file on main. Record the merge commit and official problem-page status before reporting acceptance. [Problem page](https://www.lefttosolve.com/p/mo-238755)

The PR body is prepared in [PR_BODY_DRAFT.md](PR_BODY_DRAFT.md).

The optional [prepare_mo238755.sh](prepare_mo238755.sh) script copies the exact proven bytes into an existing checkout and verifies both the candidate and registered statement SHA-256. Run `bash prepare_mo238755.sh CHECKOUT [Counterexample.lean]`. Supplying the Lean file uses only local reads. With the path omitted, the script reads the pinned source with GitHub CLI. It preserves any different proof already at the destination and leaves submission to the upstream client.
