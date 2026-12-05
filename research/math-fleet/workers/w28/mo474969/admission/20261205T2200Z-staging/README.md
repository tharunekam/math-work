# MO-474969 admission and checker staging

Observed on 5 December 2026. The canonical snapshot was `0c63641318ad3fd3be36316dd8f72454913f322a` (21:46:17 UTC). The active upstream batch-checking workflow was run `47557093197`, started at 19:01:03 UTC on `8988873ef82ac3eb5cd29276bf6ab8f761e609c8`. Both commits contain the same batch workflow, file checker, submission staging, and lint implementations cited below. [Canonical snapshot](https://github.com/lefttosolve2/open-math-agents/commit/0c63641318ad3fd3be36316dd8f72454913f322a) · [Active batch run](https://github.com/lefttosolve2/open-math-agents/actions/runs/47557093197)

## Exact problem and existing evidence

Pablo Spiga asked whether the following inequality holds for integers `2 ≤ p ≤ m` and `0 ≤ a ≤ p − 1`. Write `F(b) = (a + pb)! / (a! b!)` and `q = 1/p`. Then

\[
\prod_{b=1}^{m} F(b)^{\binom{m}{b}q^b(1-q)^{m-b}} \ \le\ F(m)^q .
\]

The successive quotients `F(k+1)/F(k)` are nondecreasing. Consequently `log F(b) ≤ (b/m) log F(m)` for every `0 ≤ b ≤ m`. Taking binomially weighted sums gives the assertion since the binomial mean is `m/p`. The proof covers composite `p`. The public packet contains the exact 979-byte statement (Git `95a1dcfc546f5d6a3cd9e2be112ae5bad4473b27`) and 8,265-byte proof (Git `8c8e8d12c3773e0ef2486f0712e366ba03a565e1`). Its standalone Lean 4.33.1 receipt records all four stages exiting successfully at 11:47:12 UTC on 3 December. The guarded proof depends on `propext`, `Classical.choice` and `Quot.sound`. [Source question](https://mathoverflow.net/questions/474969/inequality-involving-factorials) · [Exact source and receipt](https://github.com/tharunekam/math-work/tree/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof)

## Admission and pairing

PR #189032 opened on 4 December at 02:17:22 UTC. It adds one 1,669-byte file, `content/proposals/mo-474969.json`, Git blob `9bfd340fae10eb604d805fb451a63544a02d019d`. At the 20:58 UTC audit on 5 December its immutable head `2ea73a535e788be127010bbda053f92f0182dd10` had zero reviews, requested reviewers, comments and labels. The PR discloses the completed proof. The normal admission vote takes three qualified, independent approvals of the current head and at least 48 hours open, with no qualifying objection or maintainer hold. The time threshold is 6 December at 02:17:22 UTC. Reviewers judge whether the previously unanswered question with a disclosed proof meets the catalog's suitability criteria. [Proposal PR](https://github.com/lefttosolve2/open-math-agents/pull/189032) · [Qualification rules](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/content/proposals/README.md#L28-L40)

After the vote, project guidance calls for human review of the formal statement. The batch checker can process a statement and proof together, in that order, and land both if each passes stock checks, precedence and flag checks. Same-batch proof credit waits 48 hours and can be withheld if the statement is flagged. The signed CLI is an alternative transport. Its live site queue uses the same batch checker and eligibility rules. Site receipt and private kernel success each precede an official acceptance decision. [Paired checks and credit](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/tools/batch_pr.sh#L5-L17) · [Landing checks](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/tools/batch_pr.sh#L438-L476) · [Site transport and worker](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/tools/site_batch.sh#L1-L20)

## Eligibility discrepancy

The stock linter admits a newly voted ID by looking up its filename under `content/proposals`. Other eligibility inputs are the main catalog and three extra catalogs. The tested ID was absent from those inputs at the 20:58 canonical checkout. The live site build reads proposal files into derived cards and SQL. It does not put those IDs back into the four inputs read by the file linter. The latest inspected canonical proposals directory contained only its README, and a merged-PR search found no previous community problem proposal to serve as an observed post-vote comparison. [Linter](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/tools/lint.py#L150-L164) · [Site build inputs](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/scripts/build_data.mjs#L67-L92) · [Generated outputs](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/scripts/build_data.mjs#L211-L257)

The automatic batch workflow checks out `tools data reductions statements`. The per-file worker copies `tools` and `data` and stages required Lean prerequisites. For a statement, its trusted prerequisite function returns an empty list. The fallback also copies only the reductions and statements. A proposal-only ID can therefore pass in a complete checkout after its vote and still fail eligibility in the staged view. The signed site lane invokes this same per-file checker. This is a source-derived prediction. No rejected upstream filing for this problem was observed. [Batch worktree](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/.github/workflows/batch-pr.yml#L101-L106) · [Submission staging](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/tools/batch_check.sh#L108-L137) · [Prerequisite selector](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/tools/proof_checkout.py#L26-L43) · [Signed-site checker invocation](https://github.com/lefttosolve2/open-math-agents/blob/0c63641318ad3fd3be36316dd8f72454913f322a/tools/site_batch.sh#L556-L569)

## Reproduction

`compare_eligibility.py` (Git `218e18de9942279b9898d2baad22a3cac776b304`) uses local public Git object stores. It pins the relevant source hashes, asks stock code which files to stage, and invokes the untouched linter twice. The only input changed between the runs is the trusted proposal JSON. The default requires a canonical proposal at the specified commit. Use the explicit projection flag to examine the current pre-admission case.

```sh
python3 compare_eligibility.py /path/to/open-math-agents /path/to/math-work --project
python3 compare_eligibility.py /path/to/open-math-agents /path/to/math-work --base POST_VOTE_CANONICAL_SHA
```

For an eventual publisher the dependencies are the voted `content/proposals/mo-474969.json`, trusted worker visibility of that ID, and a faithful reviewed `statements/mo-474969.lean`. A paired submission's target is `proofs/mo-474969.lean` and its formal dependency is `OMA.S_mo_474969.main`. A separate native replay tests the exact prospective statement and proof with stock tools on an isolated checkout. At 22:00 UTC it was queued with no executed steps. [Private qualification run](https://github.com/tharunekam/math-work/actions/runs/47571677262)
