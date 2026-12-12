# E64 final publication-priority refresh

Status: PASS_BOUNDED_PRIORITY_REFRESH_WITH_EXPLICIT_LIMITATIONS.

Session: sess-20261211-2304-n2xr. Reviewer: submission_review.

The exact registered parent target is proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean. No exact competing filing was observed in the bounded sources below. This report does not claim the full Erdős64 problem is solved.

## Canonical and accepted-fork bindings

Final observed canonical main: 0fd15c1daa1426fa8cfc4054d08be9c12df5ccfe. Its exact target returned HTTP 404. The required parent import is byte-identical to Git blob f718ee013540f81edbcdcfc0f0967711bcc8c1ac (4447 bytes; SHA256 5ffe011107f2989a02a63221e0036e0a6c60b664c710317ebc733f3f323176e4).

The accepted submission branch remains at fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab, tree 93b024d561903560899db51c1c3c3cc7d8654b81, sole parent c222c2e6059b7489cb6a4632beb43a73ba3f210b. Official actual-fork acceptance is run 48915412494. This refresh did not alter its mathematical source, tested commit, receipt, or tool bindings.

All five critical checker files and catalog 9c9b1d20803851094031450fef9edfa7c1ff393a are unchanged. The full tools tree did advance from tested a5c506804bdf1b324f0661b44ec58f93eab1952b to observed 83f9c965455be41ed173b8ee5ab2ce9eae341a31. Its sole changed entry is tools/merger_loop.sh: blob 9b70c841b1be29c11337d2a1c85eeed3f2c591a3 (102164 bytes) to blob 84d00f43a780d8cb7129dd3b7a584b2dc5bd19be (105345 bytes). The accepted replay is still bound to the older tested tools tree; it has not been represented as a run on the newer tree.

## Filing observations

Both upstream and submission-fork all-state queries for this exact submission head returned empty lists. The live signed exact-path queue was enabled and empty. Both pending views were empty but cached asOf 2026-12-12T02:04:36.488Z, about 974 seconds old at their final observation.

Four 100-row open-PR pages selected 279 unique PRs updated since the previous native snapshot began at 2026-12-12T01:43:56.003858Z. A closing 100-row tail selected 49 rows, including 43 additional distinct PRs. The combined bounded set has 322 PRs.

For 321 ordinary PRs, 531 filenames were read through all-page filename calls. Every head bracket is stable, every filename count agrees with changed_files, and none matches the exact E64 parent path. The remaining PR #261717 has a GitHub HTTP 422 full-metadata exception. Its filename reader returned only reductions/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.lean; a separate exact-target request at stable head d8776cdff34a239e4a1a58c29ee11f357bfc96d8 returned 404. No changed_files count is claimed for this exception.

Existing child PR #259847 remains open and unmerged at 2e6577488179bb2a87897d6e31778b459a668bc3. It is a separate target and was not modified.

## Limits

- This is a bounded observation, not a global no-competitor claim, lock, or publication authorization.
- The four 100-row open-PR pages are ordered by updated time and include older PRs updated after the prior snapshot began. They were not acquired atomically: pagination can race with concurrent updates. The closing 100-row tail reduces but cannot eliminate that race.
- Exact filename checks cover 322 distinct selected PRs. For 321 PRs, head brackets are stable and all-page filename counts equal changed_files. PR #261717 has an explicit HTTP 422 full-metadata exception: one unrelated returned filename and a separate exact-target 404 at its stable immutable head; its changed_files count is unavailable.
- Both pending views are cached asOf 2026-12-12T02:04:36.488Z and were about 974 seconds old at the final native read. HTTP response freshness does not make this snapshot live. The signed queue independently reports enabled=true and live=true.
- No exact-head PR was present in the observed all-state queries for upstream or fork. These results can change after observation, and they say nothing about other uninspected heads.
- Official actual-fork acceptance belongs to run 48915412494, fork fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab, base c222c2e6059b7489cb6a4632beb43a73ba3f210b and tools a5c506804bdf1b324f0661b44ec58f93eab1952b. The newer main tools tree 83f9c965455be41ed173b8ee5ab2ce9eae341a31 is not the tested tools tree; only merger_loop.sh changed, while the five critical checker files, catalog and prerequisite identities are unchanged.
- This task did not create a PR, update a shared claim, modify mathematical source, or change the existing child PR #259847. Any later authorized isolated evidence checkpoint is reported separately.

## Evidence and verification

final-priority.json is the concise machine-readable result. github-observations.json retains canonical/fork readbacks, projected roster observations, individual head/filename readbacks, retries and the 422 exception. The two native-refresh JSON files preserve the exact service bodies and headers. verify-observations.py performs local consistency, Git-blob identity, count and scope checks; it performs no network or remote mutation.

SHA256SUMS.json inventories the frozen local files; any later isolated Git checkpoint is reported separately.
