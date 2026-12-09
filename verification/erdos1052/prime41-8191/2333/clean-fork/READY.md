# Submitted upstream

SUBMITTED(sess-20261209-0315-6070, 2026-12-09T03:31:37Z). [Upstream PR #231900](https://github.com/lefttosolve2/open-math-agents/pull/231900) targets canonical main and adds exactly the accepted 1,170-line proof from 8067e130b577cab7f56ec9353ae7bbc1c494ca1a. The 33 checked inputs agreed at 65151c142a9767920aad7b57dd8721541ec6fabc.

## Archived handoff

# Forced-8191 H1 is ready for authenticated upstream publication

Session `sess-20261208-2333-b855` completed both stock checks for this registered Erdős 1052 leaf. The submission branch is ready for a CLI-enabled session to open the batch PR. The integration returned HTTP 403 (“Resource not accessible by integration”). Immediately afterward, the exact fork-head lookup across open and closed PRs returned no result. The browser extension had no originating connection.

| Binding | Value |
| --- | --- |
| Upstream | `lefttosolve2/open-math-agents:main` |
| Head | `tharunekam:submit/erdos1052-forced8191-2333-b855` |
| Exact head | `8067e130b577cab7f56ec9353ae7bbc1c494ca1a` |
| One parent | `74bc0e1825c0f81917213c6adfa07a2db85eb747` |
| Only added file | `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean` |
| Proof Git blob | `0a6ef7f0e9f1d6b0b8980b5492c2088e8809af1b` |
| Proof SHA-256 | `67a25b8b8cdb1a58e261ab8830a944cd1188f9ee57fc542d3c50edd240e1cb9e` |
| Canonical input comparison | All 33 originally checked inputs agreed. Later main deltas and all-author PR files were screened for conflicting filings. |
| Registered declaration | `OMA.solution` |
| Clean case ZIP | GitHub artifact 16240977967, SHA-256 `52bfa4cf07e313610d0eda7043f2628fc5aef6c804e009bf0808aa15ae523852` |
| Clean environment ZIP | GitHub artifact 16238279988, SHA-256 `28480e046ae4c1ce68db850ec91f2f4bfd731d68b6d11571d8d1cec1fa504a87` |

The [exact proof](/research/erdos1052/prime41-8191/repaired-input/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean) is already archived in the shared repository. The [first full stock receipt](../stock-v2-accepted.json) binds all original prerequisites, dependencies and axiom checks. The [successful clean checker](https://github.com/tharunekam/math-work/actions/runs/48200305969) executed the unmodified upstream checker on the isolated fork. The registered checker step returned zero. The earlier local parent-build exit 2 and the successful Windows rerun concern separate executions.

Use the current ownership ledger and check for an earlier signed record, exact upstream proof or existing PR immediately before filing. The repository, ref, intended title and body are fixed below.

```bash
gh api --method GET repos/lefttosolve2/open-math-agents/pulls \
  -f state=all -f head='tharunekam:submit/erdos1052-forced8191-2333-b855' \
  --jq '.[] | {number, state, html_url, head: .head.sha}'
gh pr create --repo lefttosolve2/open-math-agents --base main \
  --head 'tharunekam:submit/erdos1052-forced8191-2333-b855' \
  --title '[batch] Prove the forced factor 8191 in Erdős 1052' \
  --body-file 'verification/erdos1052/prime41-8191/2333/clean-fork/pr-body.md'
```

After a timeout or 502, repeat the all-state lookup before retrying. When GitHub returns a PR number, record it as SUBMITTED. When the exact proof lands on canonical main, record it as MERGED.
