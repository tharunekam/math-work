# Exact source-check package

The candidate and the copy under proofs/ have the same frozen SHA256. The reduction snapshot is also copied under reductions/ so the unchanged repository linter can resolve it without symlinks.

Run `python3 check_source.py --repo /path/to/open-math-agents` with the selected repository checker at e191f84ed55c2358d609a1160837cbc1397e06bd (or the recorded byte-identical current-main checker). The auxiliary script requires an explicit checkout path and verifies the linter hash before execution.

The controller made two packaging changes after the original authorship check: the workspace-specific default became a required --repo argument, and exact input bytes are checked by SHA256 instead of requiring a particular symlink arrangement. The same unchanged linter passed on the same frozen proof after those changes. SELF_CHECK.json remained byte-identical. The Lean proof, registered statement, hosted driver, workflow and official checker were unchanged.

This source check is separate from actual Lean compilation and does not claim kernel acceptance. Runtime evidence is recorded separately for the exact source commit.
