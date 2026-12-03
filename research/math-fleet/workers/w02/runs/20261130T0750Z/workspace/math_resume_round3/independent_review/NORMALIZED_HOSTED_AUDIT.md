# Independent audit of the normalized-growth and closed-neighborhood helpers

**Confirmed. All eight reviewed research theorems and their eight independent statement guards passed the owner’s pinned Lean kernel on the first attempt.** The exact accepted H1 proof and its parent reduction were part of the dependency build. The result records research-helper acceptance. The catalog’s asymptotic ratio question remains open in this work.

| Evidence | Independent finding |
|---|---|
| Hosted run | Run 46378174960, attempt 1, job 141710584494 completed successfully on the w02 branch at commit 0afcdae17c39aa488a2d869c0ec219174653338b. All job steps succeeded, including the final gate after artifact upload. |
| Artifact | Artifact 15357322847 belongs to that run, repository, branch and head. Its 31,685-byte ZIP has SHA-256 60ad3818d5e6df1a2386055190ac8913297e1e66951852271a16800ff76f9782, as published by the owner API. All 17 ZIP entries passed CRC checks and matched the extracted files. All 16 other files were accounted for in SHA256SUMS, and every digest matched. |
| Source and guards | I independently fetched all five reviewed files at the exact source commit. Their file sizes, Git blob IDs and SHA-256s match the earlier source manifest. The three submitted Lean files match the copies in the archive. The workflow and driver digests recorded by the hosted job match the corresponding immutable bytes. |
| Accepted H1 | The 8,019-byte proof matches owner commit 74b5efb5646f9b8835085af94ec7289d431e16b0, blob 37eb99e44530cb498595f9499bad56b0913eef81, SHA-256 c0262de13ca69107971524225a685e22ae26ee4e72c307e6767b8fb458acb5a3. Its parent reduction matches owner commit e191f84ed55c2358d609a1160837cbc1397e06bd, blob e7be8de4faaf2eb62839ea36be8fc5ea1207e753. |
| Compiled inputs | The dependency module is exactly the accepted proof followed by the 395-byte reviewed aliases. Its SHA-256 is 1d6c4890d5a499dd99c20f3d369f9dd5eb12aad0d0105b9d1fcc51e7a7dc8f88. The 16,355-byte guarded helper is exactly the reviewed helper, one line-feed byte and the independent guards. Its SHA-256 is 7235828350cdc423c52b2f032b33f1b36b86188832de6769955616c45b8ac565. |
| Hosted compiler | The accepted dependency built in 268.19 seconds. The guarded helper compiled in 3.83 seconds. Both actual commands returned exit code 0. The pinned toolchain was Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, with formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Every recorded package revision and tool version agrees with the independently audited finite-cover run. |
| Named axiom reports | The real kernel log contains precisely 16 distinct reports in the expected order. Each of the eight theorems and eight guards reports only propext, Classical.choice and Quot.sound. The re-parsed reports match the archived result. The helper's line 204 generated one nonblocking style warning about letI. |
| Independent gate replay | The unchanged source-reviewed driver used the exact frozen adapter, checked against an independent fetch at owner commit e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8. I reconstructed and rehashed the genuine raw commit for the adapter's checkout identity check, supplied the original hosted execution identity, and ran the unmodified gate on the archived evidence. It passed. Lean itself ran on the owner infrastructure. |

The machine-readable audit lists every declaration and reproduces all five source identities, both exact invocations, dependency provenance and the recorded compiler environment. The independent replay can be repeated from the workspace root.

    python -B math_resume_round3/independent_review/audit_normalized_run.py

[Owner workflow run](https://github.com/tharunekam/open-math-agents/actions/runs/46378174960) · [Owner verification job](https://github.com/tharunekam/open-math-agents/actions/runs/46378174960/job/141710584494)
