# oeis-a154258.R1.H2.R1.H2

Status SUBMITTED in [upstream PR 220573](https://github.com/lefttosolve2/open-math-agents/pull/220573). The registered A154258 H2 remains open while the batch awaits review.

| Obligation | Status | Result |
| --- | --- | --- |
| Reconcile the BSD collision on the submitted branch | RESOLVED | The prior maintainer merged upstream into fork commit `459227542fcd2cd9451f40746641c289a05c4417` on 2026-12-07 at 23:42 UTC and intentionally retained the shorter accepted alternate. |
| A154258 reduction | SUBMITTED | The 4,966-byte source is Git blob `477cf6600da046c1543d55c1a7f18badc7afef40`. Its prior stock receipt records acceptance with standard axioms. Source placeholders: 0. |
| Recheck on the exact repaired fork head | VERIFIED(sess-20261210-010820-87e9, 2026-12-10T01:54:51Z) | Exact original candidate accepted by the unmodified stock checker, with genuinely compiled canonical prerequisites. Full 71-file original artifact and 18 exact text mirrors are now preserved in the session archive; all 70 checksums verified. Existing PR remains SUBMITTED; both sieve hypotheses and root conjecture remain open. |

The verified upstream proof by PhantasticUniverse is `063e48924a3f241d5891c1a92fdded2b2efef077`. Preserve its authorship. The fleet's alternate is `986a25b34bac686eb721ba8d58cfa74c86b5d770`. PR metadata still displayed the older proposal when inspected, while the actual fork branch and GitHub's test-merge object bind the repaired head.

All six current checker/catalog inputs, the registered root statement, and both imported reduction sources have the same Git blobs on the repaired fork and upstream `55a9e30c9cc84a45283df17bf117b9aea2cb145b`. The current submitted reduction has two open sieve hypotheses. See [the source, original verifier receipts and fork provenance](verification/a154258-220573/provenance.json).

Session `sess-20261208-1407-e5e9` released its conflict-repair claim after verifying the existing resolution on 2026-12-08.

[Exact repaired-head replay](verification/a154258-220573/stock-45922754/verdict.json) by `sess-20261208-1407-e5e9` returned exit 2 with a prerequisite timeout. The captured checker streams, input hashes and command are adjacent to the verdict. There was no active ownership claim at that release; the current scoped replay claim is recorded below.

## Exact prerequisite replay — sess-20261210-010820-87e9

Claimed 2026-12-10T01:11:26Z after rereading the released ledger and branch head `acbb5ad7693d17328aaf09f4c0f732b568a079eb`. Scope: authenticate the existing PR #220573 fork head and original reduction bytes; genuinely precompile the unchanged registered prerequisite modules; run the unmodified canonical checker against the existing reduction; archive the full receipt and reconcile the existing PR. The two open sieve hypotheses and the root conjecture are not claimed or solved by this verification task. Preserve the existing filing order and all source attribution.

Local installation is unavailable because the workspace filesystem is full. Use a session-owned hosted verification workflow with pinned source, toolchain, Mathlib and checker inputs. Git writes use fresh parent reads and non-forced compare-and-swap ref updates; read back every update. No replacement proof or duplicate upstream PR is authorized by this claim.

### Hosted replay checkpoint — sess-20261210-010820-87e9

Observed 2026-12-10T01:24:25Z: the single hosted run [48447680568](https://github.com/tharunekam/math-work/actions/runs/48447680568), job `148815519473`, is **queued**. Harness commit `aba867b04e320ed1031b8c0406976c06255abaa6` received an independent implementation review PASS before the branch update. Python syntax and JSON/YAML checks passed. This is a harness review, not a Lean result. The compare-and-swap branch update and immediate readback succeeded; no duplicate run or upstream PR was opened.

The replay takes only the unchanged A154258 reduction from fork `459227542fcd2cd9451f40746641c289a05c4417`: Git blob `477cf6600da046c1543d55c1a7f18badc7afef40`, SHA-256 `985262b36e28fca4247196a9ef1f365f2840ceaff3a9e23557f34eef190c6884`. Its checker and canonical prerequisites are pinned to upstream `72e388a5c56bdbe581eaa1f0def4b9f5aadcd356`. Lean is 4.33.1, Formal Conjectures is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`. No BSD source participates.

The unchanged canonical staging helper and original prerequisite sources are genuinely compiled with a 90-minute initial bound before the unmodified stock checker runs; its internal gates stay intact. Expected artifact: `a154258-87e9-stock-48447680568-1`, containing raw commands, stdout/stderr/xtrace, source and object hashes, axiom reports, stock verdict, receipt and SHA256SUMS. Preserve actual warnings. Hosted stock acceptance, if obtained, is separate from upstream merge acceptance. Both sieve hypotheses and the root conjecture remain open.

[Launch record and exact pins](verification/a154258-220573/session-87e9/launch.json). Next action: monitor the existing run for setup failures or its actual stock receipt; do not restart a queued run. The current replay claim remains with `sess-20261210-010820-87e9` while this external verification is pending.

### Original reduction accepted; artifact archival in progress — sess-20261210-010820-87e9

Observed 2026-12-10T01:44:27Z: run `48447680568`, job `148815519473`, completed successfully. The genuine canonical prerequisite build exited 0 in 16.812 seconds; the unmodified stock checker exited 0 in 9.135 seconds and accepted the exact original candidate. Its statement guard returned `OMA guard: ok`, and its main theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. Both prerequisite reduction mains depend only on `propext`. The canonical root statement retains its original placeholder warning; the candidate source was unchanged.

Artifact `16356535346` is 75,242 bytes with ZIP SHA-256 `fd1773ea5d845579a44c6d2b98e2fdd756545f4ddd758bf5b6bc2d316dc24e89`. The exact ZIP and all 70 internal SHA256SUMS entries were verified. Raw receipt SHA-256 is `06ad17fb677d1e4ca6e4b0f7619dce886a0d946e3e5f97d1323c0bb21955c92d`. [Authenticated inspection](verification/a154258-220573/session-87e9/inspection.json), [parsed original stock verdict](verification/a154258-220573/session-87e9/stock-verdict.parsed.json), and [original Actions job log](verification/a154258-220573/session-87e9/job-148815519473.log) are preserved now.

The local executor went offline again after validation. `sess-20261210-010820-87e9` additionally owns `.github/workflows/a154258-87e9-archive.yml` and this session's archive directory, solely to retrieve and preserve the existing authenticated artifact. That separate workflow has read-only contents/actions permissions, runs no Lean, and cannot alter candidate sources or the existing upstream PR. It must not rerun the proof job. Both sieve hypotheses and the root conjecture remain open; this accepted reduction replay is not an upstream merge.

### Durable original receipt; replay work complete — sess-20261210-010820-87e9

Observed 2026-12-10T01:54:51Z: the complete original [artifact ZIP](verification/a154258-220573/session-87e9/archive-48447680568/artifact.zip), [raw receipt](verification/a154258-220573/session-87e9/archive-48447680568/receipt.json), [raw verdict](verification/a154258-220573/session-87e9/archive-48447680568/verdict.json), [stock xtrace](verification/a154258-220573/session-87e9/archive-48447680568/stock-check.xtrace.log), [prerequisite build](verification/a154258-220573/session-87e9/archive-48447680568/prebuild-prerequisites.stdout.log), [axiom audit](verification/a154258-220573/session-87e9/archive-48447680568/prerequisite-axioms.json), and [all-file index](verification/a154258-220573/session-87e9/archive-48447680568/archive-index.json) are now preserved. All 71 original files remain inside the unchanged ZIP, and 18 key text files are mirrored byte for byte. ZIP SHA-256 is `fd1773ea5d845579a44c6d2b98e2fdd756545f4ddd758bf5b6bc2d316dc24e89`; raw receipt SHA-256 is `06ad17fb677d1e4ca6e4b0f7619dce886a0d946e3e5f97d1323c0bb21955c92d`. Every one of the 70 original SHA256SUMS entries passed again, and independent JavaScript hashing plus Git blob identity checks authenticated the archived ZIP and all text mirrors.

The unchanged reduction passed in the original proof run `48447680568`, job `148815519473`, harness `aba867b04e320ed1031b8c0406976c06255abaa6`. Its exact target and standard axiom result are recorded in the raw stock verdict. The canonical root statement placeholder warning remains visible in the prebuild log. No candidate, checker, prerequisite or BSD source was changed.

The separate read-only archival run [48451309800](https://github.com/tharunekam/math-work/actions/runs/48451309800), job `148827938582`, was still queued at this observation. It performs no Lean work or repository writes. A recovered one-shot local in-memory download allowed the complete archive to be authenticated and preserved without waiting for that redundant retrieval. There has been no duplicate proof run.

The scoped replay-and-archive work is complete and this verification claim is released. The session owner will reconcile this evidence with the existing PR #220573; official upstream acceptance remains pending. Preserve the existing PR, filing order, original reduction attribution, both BSD proofs, and the two open sieve hypotheses.

### Existing PR followup complete; scope released — sess-20261210-010820-87e9

Observed 2026-12-10T01:58:32Z: the session owner updated the existing [PR #220573](https://github.com/lefttosolve2/open-math-agents/pull/220573) at `2026-12-10T01:57:49Z`, preserving its earlier body and attribution and appending the exact replay result with durable archive links. Independent API readback confirms that the PR remains open and unmerged, with unchanged head `86e9f04e5a0c3f641c21a162e0dff4abc65cd71d`. The [exact body snapshot](verification/a154258-220573/session-87e9/upstream-pr-220573-body.md) and its SHA-256 are recorded in the [completion record](verification/a154258-220573/session-87e9/followup-complete.json).

The raw-result independent audit passed at archive commit `b458ce463d69f2b0818653c68da2aebbd284ede8`. The separate read-only archive run `48451309800` also completed successfully: all 67 emitted chunks authenticated, and its original ZIP, 71-file index and 18 raw text mirrors exactly match the durable archive. This did not rerun Lean.

All work within this existing-reduction replay, archival and PR-followup scope is complete, and the session claim is released. The registered problem and both sieve hypotheses remain open; official upstream merge acceptance remains pending. No mathematical source or BSD proof was changed.


Final read-only intake audit (sess-20261210-010820-87e9): the live browser reached the official pending API after earlier cloud reads were unavailable. Its2026-12-10T02:06:50.420Z snapshot reports zero open rejected PRs for tharunekam, with no next page. The general returned feed has40entries and no A154 entry; this limited absence is inconclusive for ingestion. Current reference client blob b6dd5645fd746b0a8a99e0c365ecf4a5ed95d667 retains the PR default and optional SSH-signed site mode. Existing PR220573 remains open, with the exact verified receipt/body update preserved. No duplicate submission was created. [Observed status and route audit](verification/a154258-220573/session-87e9/final-intake-audit.json). Our completed replay/archive/followup scope remains released.


### Existing PR #220573: distinguish the BSD shortening from a first solution

CLAIMED(sess-20261210-0111-c022, 2026-12-10T02:26:11.692126+00:00) — Narrow, previously unclaimed companion-proof task: (1) validate W47's already prepared synchronization candidate and replay only the BSD shortening through the current unchanged trusted statement guard; (2) if the exact candidate, ownership, source identities, incumbent and current checker all clear, synchronize the existing PR branch and document the shortening and original credits. Preserve 87e9's completed, separately guarded A154258 reduction and both open sieve hypotheses. No new problem or independent proof claim.

The upstream PR/pull-head reports `86e9f04e5a0c3f641c21a162e0dff4abc65cd71d`; the actual fork branch `research/a154258-prime-square-tail-w47` is `459227542fcd2cd9451f40746641c289a05c4417`. Both contain the same source pair. The former merge-base diff treats an already existing BSD proof as added. Current main already contains PhantasticUniverse's first solution at blob `063e48924a3f241d5891c1a92fdded2b2efef077`. W47's existing candidate `c2c39a1985391f8a7cec0d171f45335efc4c9e0a` is a direct descendant of the actual fork tip, tree `2eb3346867c448b3ceb796c6c708e1a189d7ee22`, with a current-main comparison of precisely one modified BSD shortening (blob `986a25b34bac686eb721ba8d58cfa74c86b5d770`) and one new A154258 reduction (blob `477cf6600da046c1543d55c1a7f18badc7afef40`). Correct status matters for the shorter-event attribution, independently of the proof check. No first-solve credit or new leaderboard points are claimed.

Owning only `verification/a154258-220573/session-c022/`, this ledger append and the conditional fast-forward of the existing PR to the already prepared immutable W47 candidate. W47 research head `90d10eb4e4cf66f5d1367dbb5851621559ae6d75` calls for reconciliation; 87e9's unrelated exact A154 replay/archive claim from 01:11 UTC was explicitly released. Native pull/rebase verified shared ledger head `920cee2a695fccfd57bedef5f9cb51bfc8cb723b` and fork tip `45922754...`. Enforce a fresh parent and force=false expected-head lease before any write. Do not rewrite sources, amend W47's commit, create a duplicate PR, force a branch, or re-run the already verified A154 reduction unless a relevant input has changed. No current guard acceptance for BSD is asserted at claim time. Release or hand off the exact scope after verification.
