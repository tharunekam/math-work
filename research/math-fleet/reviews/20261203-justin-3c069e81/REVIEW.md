# Independent review of the Justin Sun Prize selection audit

The pinned index and the separate public PR-head snapshot support the handoff's counts. They provide no exhaustive exclusion of first-proof priority. This review checked the index, the candidate and screening reports, and the recorded ownership attempt. It did not compile target proofs, adjudicate a submission, or verify payment.

## Catalog counts

The catalog at `f6ef7124a8569d2549c2614c6cf64e8da9b32d5e` contains 1,072 distinct identifiers. Legacy eligibility is Yes for 102, No for 920, and the remaining 50 refer to the MathDB pilot. Within the 920, 628 are Open/Lean No and 292 are Solved/Lean No. All 102 with eligibility Yes are marked Solved. The Lean index reads Yes for 101 and reports a proof without a located standalone source for one.

| Solver status | Lean status | Legacy eligible rows |
| --- | --- | ---: |
| Unclaimed | Unclaimed | 92 |
| Unclaimed | Claimed | 4 |
| Claimed | Unclaimed | 4 |
| Claimed | Claimed | 2 |

The two sets of 96 intersect in 92. Their union contains 100 identifiers. Unclaimed can include a pending claim or a publicly registered candidate. Counting rows cannot establish authorship, originality, verification or an individual's entitlement. The revised handoff identifies the two overlapping 96-entry sets correctly.

The detailed record classification totals 67 recorded sources, 34 reported complete sources explicitly awaiting independent verification, and one catalog source gap for which other public records were found. These are classifications of the catalog wording. The 101 rows with formalization URLs have 98 distinct first URLs, so describe them as 101 catalog rows with source links.

## Expanded search

I independently matched JSP identifiers against **tip commit subjects** in the saved snapshot. I obtained 5,111 refs, 5,077 distinct tip commits, 289 of the 292 matching at least one subject, and exactly three without a match: JSP-001058, JSP-001067 and JSP-001070. The three detail records explicitly identify incomplete Lean coverage and pending independent review of the mathematical claims. Among the 292, the four range counts are 84 (1–399), 102 (400–699), 103 (700–1022) and 3 (above 1022).

A PR's tip subject is different in principle from its title, PR body or theorem. This sweep did not inspect every PR, prove the reported theorem matched the original scope, compare all independently corroborated public dates, or rebuild the code. The separate 103-record late-catalog sweep sampled GitHub PR search results and inspected selected Lean sources. Its 89 linked files are source leads, not 89 independently verified full proofs. A prior partial, mis-mapped or invalid proof does not establish earlier completion. Closure of a PR also does not erase a valid author's prior public contribution. The defensible conclusion is that the screen did not establish a first-priority opportunity in the records examined.

The new handoff appropriately distinguishes the 628 Open/Lean No legacy entries and 50 MathDB entries from this 292-row screen. Its list of three finite-witness investigations records research leads. JSP-000801's witness would answer the explicit inequality in Erdős 963; the original also requests an estimate of the extremal function. The handoff preserves that broader scope qualification.

## Award and lease evidence

The general legacy shares are 70% for the first solver and 30% for the first Lean formalizer. A problem-level USD 1 million gross pool applies to designated Pinnacle problems. Ordinary legacy rows have committee-assessed awards and no cash amount or payout guaranteed by their availability, flag or PR. The organizer specifies stablecoin disbursement after verification. Pilot percentages and submission routes are different. [Selection rules](https://www.hejustinsun.com/prize/rules) · [Legacy workflow](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/docs/award-process.md)

The saved control snapshot is revision 1579, commit `b262549389c33a2fc74c035875174c625362e2c0`, blob `3c7885e690284de295913655dfbace577c975939`. Comparing the recorded acquire time with each worker's lease start and expiry, all ten leases were active at 2026-12-04T00:12:36.139248Z. The w04 proposal records busy, unchanged, generation 12, and expiry 2026-12-04T01:41:27.700753Z. The receipt records no control mutation or new target claim. This is a timestamped snapshot; a later attempt must check current control.

## Inputs inspected

The following SHA-256 digests identify the exact local inputs used in this review. Directory names describe the audit workspace before the handoff package was assembled.

| Input | SHA-256 |
| --- | --- |
| `HANDOFF.md` | `f01dc3d02a4d92e7e417214d748488556aefc28279529a6018f11d8cbe1372d3` |
| `prize-awards/problems/README.md` | `9c264c818d191e63d2042faa2f45303e8546aa9744b3ea5403b4b5dd1e780a19` |
| `eligible-audit/README.md` | `a154a2908fd94f749e5510c6ffc8c2e25eaacebf76d67dcfd18ca700cbba2a02` |
| `eligible-audit/build_audit.py` | `63f8fb32e60e82e7dd69aeb56cd2d69943ede3d30fe5880814b9b16ef1557072` |
| `eligible-audit/eligible.json` | `d01670324998873bb326965a6ef9b5fd7491e73b16bff33f1250b5398dd98de8` |
| `eligible-audit/expansion-1-399.md` | `3cc09f86999aa9b7c826626370fab23a5e18be01053672409dbf8fb92d9cdd4a` |
| `eligible-audit/expansion-1-399.json` | `cfdfd4471a56e38354a202ddb681f0d65e7d47c20f5fabf0355117b9416fd297` |
| `tractable-audit/AUDIT.md` | `6bc59f0cb528ac65fd5960ea8a423c8894f2e0b709079ea6f77db442a390d217` |
| `tractable-audit/pr-heads.tsv` | `6a055dcc4043a0ef7e591a6a6cf13171949d51b4ac8728e6fd84fb74ad0d9b29` |
| `tractable-audit/screen-results.json` | `929e0b1d6769733b24d93b3ff31df4d89e808668036409e4f74f52b52ab5037f` |
| `tractable-audit/screen.py` | `a8dafa4a2b71e30691d382f5c030d244802785adaef462a3bfd7c3b6ba8aa00d` |
| `rules-audit/late-candidates/README.md` | `33190b6ea7e7cbf26344e1453802fde5f1720c8667fbe6af2a3d355cd6b808a2` |
| `rules-audit/late-candidates/pr-screen.csv` | `c799c1d516e7c4aca044f2ac316f17d70da84a816d057fa575ba020b828a7dd5` |
| `rules-audit/w08-feasibility.md` | `5bd0cf50c343a4e9381edd05c68fe8e3673b409ef62f3ce8fb2de3128513b421` |
| `coordination/latest-overlap.json` | `05e0e618737ca1aed9bdc44105f976d202707e0c0997b35f4a532ecc6678af90` |
| `coordination/acquire-20261204T001236139248Z/CONTROL.json` | `6d51a8bf55f5b65a11fcae0d065cba820398568aab344961a6fd944e90a951a1` |
| `coordination/acquire-20261204T001236139248Z/action.json` | `f946a49d7c4e854f0358918971ab2537233bc669c60157814c695bca45c0c296` |
| `coordination/acquire-20261204T001236139248Z/proposal.json` | `85f6f646f18d9dea1a81d95893ba9e751d8d3917581217bddba754bf9dbaa653` |
| `coordination/acquire-20261204T001236139248Z/verification.json` | `8f7ce01b48185a3768c5bdb8cc5989f7252fd7bdde066bd94606df331a33ee1e` |
