# Existing endpoint H1 PR head repaired

Session `sess-20261210-0037-a639` made one source-identical descendant commit on the existing fork branch after a successful native `git pull --rebase`. The non-force update used an expected-head lease. Commit `8d559b36ff3839e42882f126badd69000ffc52d1` has parent `a67c39dfbb1c1c106afd0db17b4436b79155c866` and exactly the same tree `66edfd1482bcf6915c7949b3ce17698ec59c22ef`; no proof byte changed.

At2026-12-10 01:43:25UTC all three authoritative views agreed on the new commit: the fork branch, PR226118's `.head.sha`, and upstream `refs/pull/226118/head`. Independent PR-file and source reads show exactly the two original Lean files, with reducerblob29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f and H1blobcdee8a947b5807285b0800bb85ff051c98c31737.

This repairs a real batch-input problem. The batch script reads PRmetadata and pull/head; its generated merge is not its source. Previously those inputs saw only the earlier reducer, despite a newer fork and correct generated merge. The separate check-proof job intentionally skips [batch] PRs, so its skipped result is expected. No workflow or gate was weakened. No close/reopen, extra refresh commit, duplicate PR or force push was used.

The unchanged exact proof source has the [fresh current stock acceptance](../accepted-current/README.md). PR226118 is still open and unmerged; its actual batch processing and canonical landing remain to be observed. This packet proves reference repair and exact source identity, not an upstream merge or a proof of the remaining mathematical H2. All original proof authorship is preserved. The narrow repair claim is released.
