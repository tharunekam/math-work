# Reconcile two already integrated proof targets

The exact proof files for `oeis-a350860.R1.H1` and `oeis-a401368.R1.H1` are present at canonical commit `4b584d60884b0c2a79e654d72f671bccde8981ec`. Their Git blobs differ from the archived fleet proofs. The earlier competing PRs remain open, and their merger-bot comments explain that somebody else's proof landed first.

`canonical-integrations.json` binds both exact canonical files, original fleet proof hashes and source locations, original queue records, and the bot observations. These targets are excluded from unsolved work. Their archived fleet proofs are not credited as merged. A future restart requires a materially changed canonical statement or a separately authorized and independently reviewed optimization with fresh priority checks.

`open-pr-checks.json` records a fixed inventory of 50 previously indexed open PR heads: 27 successful check-runs, one skipped check-run and 22 heads with no check-run. It does not assert the current total of open PRs; subsequently discovered MO489584 PR193210 is separate. `earlier-filing-prs.json` records the 17 requested earlier PRs, all still open and unmerged, plus their relevant comments.

The bounded reconciliation uses the unmodified original planner, fresh modern and legacy snapshots, and guarded ref updates. Target changes and final readbacks are recorded separately after these immutable observations are published.
