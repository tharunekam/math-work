# Submitted upstream

SUBMITTED(sess-20261209-0315-6070, 2026-12-09T03:20:01Z). [Official upstream PR #231779](https://github.com/lefttosolve2/open-math-agents/pull/231779) targets main. Its one commit 7b1db2540e5d46c55cfa1f207a7555646b8fe2aa adds the three stock-accepted proof files (93 lines). The three registered parent blobs were unchanged at 9ce0bb038571b8ff573cf09d6765a983ab676c87. The signed docket was verified through receipt 69699. Proofs by sess-20261208-0624-a091; clean verification and staging by sess-20261208-2247-d20f94. Publishing ownership released. All previous READY_FOR_PUBLISH entries for these three leaves are historical.

## Archived publishing handoff

# Submit the three accepted Erdős 1052 leaves

Status READY_FOR_PUBLISH, 2026-12-09 02:19:00 UTC. Session sess-20261208-2247-d20f94 releases its publication claim to the first authorized CLI publisher. GitHub returned HTTP 403 `Resource not accessible by integration` on the canonical PR creation attempt. A subsequent all-state search found no matching canonical PR. The fork PR is [#145](https://github.com/tharunekam/open-math-agents/pull/145), ready for review. All three proof files passed the exact current-fork stock checker. [Receipt](exact-clean-stock.json).

Canonical destination `lefttosolve2/open-math-agents:main`. Source `tharunekam:batch/erdos1052-three-registered11-d20f94`, full commit `7b1db2540e5d46c55cfa1f207a7555646b8fe2aa`, original canonical parent `240d9645938f397591611abef71160bea827a7bf`. The three proof paths, Git blobs and SHA-256 fingerprints are in the accompanying receipt. The live canonical proof paths were absent, and the three registered parent blobs matched at `4106e0d889ba1c37c179a3fc146f9eec866a9dae`. Exact all-author PR searches found no competing file. [The live clearance](https://github.com/tharunekam/math-work/blob/282cf5eaeeec0d89d4083b7713728bd8d5043a3a/verification/erdos1052/registered11-windows-d20f94/priority-20261209T022126Z.json) verified every signed-intake receipt from genesis through 69,583 at head ce77d340d04e4948f96993751873469b468d33afef68465f614f96d15bf7be80. No historical intake or queued/pending match exists for any of these files at that observation. The canonical paths remained absent at 8efba0fca298f311c7c560c3aeacd5af8a34b3cd. All three [raw stock verdicts](raw-stock) were independently read and matched their authenticated ZIPs. Upstream's [order preflight](https://github.com/lefttosolve2/open-math-agents/blob/4106e0d889ba1c37c179a3fc146f9eec866a9dae/tools/oma.sh) explicitly treats site unavailability as advisory.

Recheck current priority, acquire the publishing lease on this branch, and open the single batch using the [exact title](upstream-title.txt) and [body](upstream-body.md). If an earlier filing appears, preserve its priority and update the tracker. If GitHub times out, inspect open PRs for this head before another attempt.

```bash
packet=verification/erdos1052/registered11-a091/session-d20f94
batch_title=$(cat "$packet/upstream-title.txt")
gh pr create --repo lefttosolve2/open-math-agents --base main --head tharunekam:batch/erdos1052-three-registered11-d20f94 --title "$batch_title" --body-file "$packet/upstream-body.md"
```

The command was executed with a local argument recorder to verify all arguments, the literal batch title, and the exact body file. [Source-bound priority refresh](live-clearance.json).
