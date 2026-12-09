# Actual native diagnostics: December 9

Inspected the exact push workflows of the three pinned valuation commits, not just a previous status summary.

- ce3df171625f71724bf3342e956ffe3af3a4d932: run 48031861010, job 147358620127, completed success.
- d9528dd4c1ea7aebdf65f4086d32ef52a8c23067: run 48032105606, job 147359468799, completed success.
- 5558eb5a01a6996d301a01ee47f4da9980247110: run 48032649103, job 147361334206, completed failure. Downloaded the actual job log: at 04:09:10 UTC, TwoFiberBudget.lean:17:2: error: interval_cases failed: could not find upper bound on b. The conjunction hypotheses had not been unpacked; moreover, simply deciding the conclusion of each case would be insufficient for impossible hypotheses. Replaced the failing tactic with a finite quantified implication over Fin 10, then transferred the original bounded naturals using omega. This is a source repair, not a verified native result yet. The two-fiber geometry is already settled by the separate foreground argument; no new eight-case mathematical census was performed.
- The original eleven-site assembly workflows 47767833805 and 47768693171 were cancelled, not accepted. Replacement 48229312910 and 48229312955 also cancelled when inspected. No additional geometry or assembly ownership taken.

The repair is confined to evidence/w50-integral-profile-20261206. No upstream filing. Existing workflow on this branch triggers on changes to TwoFiberBudget.lean.
