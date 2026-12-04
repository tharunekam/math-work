# Upstream and fork audit — 2026-12-04

Observed through the GitHub connector around 06:04–06:10 UTC. This is a read-only audit; no PR, branch, workflow, claim, or review was modified.

## Coverage

- All **70** open upstream PRs authored by `tharunekam`, with each current head, complete changed-file list, combined commit statuses, and pull-request-triggered workflow runs.
- All **61** merged upstream PRs authored by `tharunekam` returned by the complete search. The seven merged on or after December 3 have separately fetched merge metadata.
- All **135** branches in `tharunekam/open-math-agents`, in two pages (100 + 35).
- All fork-internal open PRs: **zero**.
- Operations registry snapshot: 104 tasks; legacy registry snapshot: 114 targets.
- Global upstream recent-open and recent-closed samples of 100 each. These are **samples**, not a full global enumeration. Candidate-specific all-author searches supplement them below.

Initial canonical main: `618a8ba165fb9d0097808c5bf546444d1790f289`.
Initial fork main: `419148536a87afab8fdf101e14adc8e6a26864f7`.
The later parent checkout used for candidate tree checks is canonical `8658cf2cd8a14e95ca39ddbbc4ac10b882920ca7`.

## CI and review findings

| Category | PRs |
| --- | ---: |
| At least one successful pull-request workflow and no other conclusion in snapshot | 39 |
| No matching pull-request workflow | 24 |
| Skipped workflow | 1 |
| Failed workflow, with runner-shutdown log | 3 |
| Startup failure, with no jobs | 3 |

Every combined commit-status response contained an empty status list. Empty status or absent workflow is not a green-check assertion. Every API mergeability result was `unknown` with `mergeable=null`; these responses do not establish a conflict.

The three workflow failures all ended with the runner receiving a shutdown signal and exit 143. They did not produce a mathematical rejection:

- [PR 176278](https://github.com/lefttosolve2/open-math-agents/pull/176278), `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H3.R1.H4`; [run 46781211575](https://github.com/lefttosolve2/open-math-agents/actions/runs/46781211575), job 143119602031.
- [PR 176270](https://github.com/lefttosolve2/open-math-agents/pull/176270), `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H2.R1.H4`; [run 46780912769](https://github.com/lefttosolve2/open-math-agents/actions/runs/46780912769), job 143118561793.
- [PR 133246](https://github.com/lefttosolve2/open-math-agents/pull/133246), `Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1.R1.H2`; [run 46344433651](https://github.com/lefttosolve2/open-math-agents/actions/runs/46344433651), job 141603322626.

Startup failures affected PRs [125277](https://github.com/lefttosolve2/open-math-agents/pull/125277), [125172](https://github.com/lefttosolve2/open-math-agents/pull/125172), and [124928](https://github.com/lefttosolve2/open-math-agents/pull/124928). There were no jobs to diagnose in those runs.

[PR 127922](https://github.com/lefttosolve2/open-math-agents/pull/127922) has a bot comment identifying a checker-side FAULT: no verdict after exit 124, three attempts, maintainer notified. A bounded rerun may be appropriate if current ownership and permission permit; it is not evidence to alter the theorem.

No actionable reviewer request was found. All open PRs had zero inline review comments. Existing top-level comments on the major batches are verification evidence and a maintainer queue request.

## Major existing full-result submissions

| PR | Problem | Current head | Observed state |
| --- | --- | --- | --- |
| [177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) | mo-341854 | `67a0d8a2ad041598284671e9e815b16821185c24` | Open; one proof file; repaired head and unchanged-byte verification documented |
| [179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) | mo-387302 | `093ea227def3252497f8b434ccbda53c6dfd5006` | Open; one disproof file; fresh official checker evidence and maintainer queue request posted |
| [179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) | mo-503885 | `f403620bf1a20a99985b45b44eb518d46e63532a` | Open; one proof file; fresh official checker evidence posted |
| [189032](https://github.com/lefttosolve2/open-math-agents/pull/189032) | mo-474969 proposal | `2ea73a535e788be127010bbda053f92f0182dd10` | Open; proposal only; existing completed proof disclosed |

These are existing owners' submissions and should not be duplicated. Local or support-repository accepted checker receipts do not establish canonical acceptance or merging.

## Recent own merges

Seven authored PRs merged on December 3 UTC: 140472, 140252, 139803, 139564, 139396, 139499, and 139104. Exact IDs, merge commits, and branch heads are in `recent-own-merges-confirmed.json`. Their retained fork branches are potentially stale, but this audit did not verify reachability of every supporting artifact or dependent link and therefore did not delete them. The last own merged PR in the complete search was 140472, merged at 2026-12-03T04:32:50Z. Later site-signed landings are separate from PR merges and already appear in the operations registry.

## Candidate-specific deconfliction

### Erdos552.erdos_552.parts.ii

The complete family search returned 19 PRs. The canonical tree has no exact parent proof. The catalog lists the parent as research-open with a $100 prize. There was no exact parent task in the retrieved operations or legacy registry.

Four related PRs are open, with their changed-file lists verified:

- 163383 and 162449 both change only `proofs/Erdos552.erdos_552.parts.ii.R3.H1.lean`.
- 117509 changes only `proofs/Erdos552.erdos_552.parts.ii.R2.H1.lean`.
- 35369 changes only `proofs/Erdos552.erdos_552.parts.ii.R2.H2.R1.H1.lean`.

No exact-parent proof filing was located in that complete search. The parent still needs live public solver/lease checks before claiming.

Canonical R1 has **three** hypotheses, not two. H1 and H2 have proofs, while H3 is the substantive unresolved signed jump-count assertion. The existing R2 reduction uses minimum-degree deficit and its saturation refinement; do not duplicate or rebrand those results. Existing whole-family research and literature must be credited.

### Erdos470.erdos_470.parts.ii

The complete broader family search returned 347 PRs across four pages. All matching part-ii titles/bodies are preserved in the candidate file. The canonical tree has no exact parent proof. The catalog lists the parent as research-open with a $10 prize. There was no exact parent task in the retrieved operations or legacy registry.

Active related reduction filings include 190309, 183348, 183288, 182318, 181558, 181221, and 180722; 4383 is an open R1.H1 proof filing. No exact parent proof filing was found. Changed-file verification succeeded for all relevant open filings except 183348, for which both file-list methods returned an internal error; its body explicitly names the deeper reduction path. Active reductions represent ongoing external work and must be considered before claiming an overlapping obligation.

## Artifacts and limitations

`open-pr-details-complete.json` is the main complete fleet PR snapshot. `fork-branches-complete.json` contains all fork refs. `exclusions.json` records exact changed paths, fork branches, and registry target IDs. Three complete runner-shutdown logs are preserved.

The GitHub searches are public-index observations, not a guarantee that unpublished research does not exist. They also do not replace the requested live site lease audit. No global all-author full-PR enumeration is claimed.


## Checkpoint packaging

`raw-audit.tar.gz` preserves every raw source snapshot and original manifest under upstream/, claims/, and scouting/. Selected evidence JSON files are also expanded beside this note.
