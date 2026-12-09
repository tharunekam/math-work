# Existing original PR verification

Both original submissions remain open and mergeable. The ordinary GitHub merge requests returned HTTP 403 with `Resource not accessible by integration`. The connected account reports repository pull access and no push, maintain or administration access. The original PR numbers and checked source versions retain their publication priority.

## MO 489584

PR #193210 has head `bd332363295700b0587aa050c96aaf824f571b6c` and adds only `proofs/mo-489584.lean`. Its Git blob `1ad430a61003a48b67b7895773546f6cc3b422c2` and SHA-256 `b3380218fb624542212e692e5684cb18d4fc9376a0980370235f854356a88867` match the accepted stock run 47731475590, job 146341617451. The raw workflow requires the exact registered theorem type, acceptance, no errors and no proof warnings. Its immutable promotion receipt records the permitted axioms and the complete verdict hash.

Canonical main `2b2306d44f27897a3fee0d0c007a8e2c82dbe4e7` has statement blob `a8ebae40168d79b9e4967653916a8150b6326c22`, exactly matching the accepted checker. GitHub reported `mergeable=true` and `mergeable_state=clean` before the guarded merge attempt at 11:33:43 UTC on December 9, 2026. The request specified the exact head SHA and the standard merge method.

The central ready registry preserves the earlier proof with SHA-256 `7e87f9ba618b39fbf9ae7ffb985af7da00c2fa92d1e9696ca4c7fce6d675a5c1`. Its `earlier_pr` field correctly holds publication behind #193210. The current PR uses the subsequently checked warning-clean version. Both source identities are recorded in audit.json.

## Erdős 107

PR #221254 has head `8dd93141f51645a2642cf3b84fc797755e07028f`. Its two reductions and eight proof files exactly match all ten Git blobs and SHA-256 values in the accepted stock run 47815976630, job 146618132124. The recovered native log includes the complete source manifest, authenticated original receipts, exact ten-file staging and acceptance gates for every checker invocation.

All eight canonical prerequisite reduction blobs match that native manifest at the same canonical main revision. The registered parent has blob `49e5000ce9d571a00068c6073c4ee970487dea8c`. GitHub reported `mergeable=true` and `mergeable_state=clean` before the guarded merge attempt at 11:34:06 UTC on December 9, 2026. Its ordinary merge request also specified the exact head SHA.

One large source-content read initially returned HTTP 429. The bounded retry at 11:32:22 UTC succeeded, and the remaining source matched both native hashes. The final audit contains all ten successful source comparisons.

## Upstream batch processing

Both PRs use the `[batch]` route. Upstream check-proof.yml explicitly skips these titles because batch-pr.yml checks and lands their individual files. Neither PR has a failed check or a review requesting changes.

The live default-branch loop observed during this audit is run 48271154739, shard 4, job 148189087171. Both PR numbers belong to this shard. The complete preceding shard log from run 48222194014, job 148024900151, is preserved. It repeatedly processed older batches and contains no reference to either audited PR.

The accepted Lean sources and native receipts already exist at their original immutable locations. This directory preserves the fresh source comparisons, canonical prerequisites, raw native logs, upstream queue evidence and precise merge responses. Readback after both responses confirms that the original PRs remain open on their verified heads.
