# Historical exact-source checks across 7,664 upstream PR revisions

We compared 122 archived fleet destinations and their in-scope prerequisites against W119's two immutable path indices. Both compressed SHA-256 values matched. Of the 122 destinations, 112 have a source fingerprint and 26 occur in at least one indexed source tree. Three sources matched the actual addition in an existing upstream PR byte for byte. The whole diff for each of these PRs was also checked, which distinguishes an actual submitted change from a file inherited from a shared comparison tree.

| Archived path | Upstream filing | Current evidence |
| --- | --- | --- |
| proofs/mo-489584.lean | #193210, tharunekam | Sole file in the owner's open fallback PR. Original stock run 47399804221 passed. The upstream workflow for this batch was skipped. |
| proofs/oeis-a220947.R1.H1.lean | #189235, magnusbjorklof | One of five actual additions in the open PR. Owner receipt 15209 predates the PR opening and is queued. |
| proofs/oeis-a261177.R1.H2.lean | #187645, UberMetroid | One of two actual additions. This location is absent from the PR title. The service additionally records two queued filings at the same path from other accounts. |

The exhaustive join contains 24,922 distinct PR-revision/path/blob matches for 183 distinct queried paths, including heavily inherited canonical files. It includes 6,751 distinct PR numbers. These counts describe overlap with the frozen trees, not 6,751 independent submissions. The full output is reproducible from the small script, pinned source and listed SHA-256. Current permissions and live service and registry priority remain independently tracked.
