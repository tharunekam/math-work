# H3 publication-priority audit

Session: `sess-20261211-2304-n2xr`. This packet is a read-only audit for the already claimed scope `prime127-H3-final-wrapper-depth-repair_n2xr`, claim commit `18dfe23a20480ee5d81d6c42743ce38aa463f94e`.

**No competing exact H3 filing was observed within the bounded evidence collected. This is not an exhaustive absence claim for all upstream open batches and is not permission to publish before the full checker passes.**

The exact target is:

```
proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.lean
```

The frozen candidate has SHA-256 `e71cfa755d362e278209908737b4e7b0f898c4578082cd1e188545a8e541ce66`. Stock run `48907726964`, launched from `01f61a3ec7760ca9c152e8256fcc4c68662c863b`, was still in progress during this audit. The packet makes no acceptance claim.

## What was actually checked

The direct upstream API returned 404 for the exact target at main `1ac12c8a6b5486bcfe974096aad9e5eabe5a9e57`. Its required parent reduction still had Git blob `512b1e587343b3b3c0e9f514e57f17aa3b7cd7df`.

At 00:47:51 UTC on December 12, 2026, the native signed queue returned HTTP 200, `enabled=true`, `live=true`, and an empty `earliest` mapping for this exact path. Both pending views, excluding different authors as prescribed by `tools/oma_publish.py`, also returned empty mappings. Their `asOf` remained **00:40:01.649 UTC**, approximately **469 seconds old**. The public response advertised `s-maxage=60`; that header does not establish freshness of the underlying pending index.

Direct changed-file inspection covered **124 open PRs by 54 authors, with 1,047 filename entries**. Every file count matched the corresponding PR metadata, and no exact or case-insensitive target match appeared. The initial 91 PRs comprise all 79 results of the ancestor-keyword query, all nine known own E1052 PRs, and three additional close-prefix results from the recent broad query.

To cover creations since the cached pending snapshot, the audit then retrieved the actual open-PR roster sorted by creation time. Its first 50 entries extended back to 00:36:26 UTC, before that snapshot. All **33** entries created since 00:40:01.649 UTC were inspected directly, without title or body filtering. Their **55** changed filenames contained no target match. Their head hashes were unchanged across the roster/file-list/metadata observations. This later audit completed at 00:48:32 UTC.

## Coverage limits

The broad Erdos1052 issue search reported **5,748** results; only its newest 100 were read. GitHub search itself caps a filter at 1,000 results. Exact quoted-path and narrower terms returned zero, but title/body search can tokenize dotted paths and can miss batches that omit the path from indexed text. Those zero results are discovery evidence, not an exhaustive file audit.

The selected direct file lists were fully paginated, and their reported counts were below the API's 3,000-file cap. All counts matched. The older selected PRs had head metadata observed immediately after their file lists; they did not receive an immutable before/after head bracket. The later 33 newly created PRs did receive a stable head bracket. Later changes and newly opened PRs require a fresh check. Updates to older batches outside this bounded set remain outside coverage.

## Refresh before publication

Run the native read-only refresher from the repository root:

```sh
python verification/erdos1052/session-n2xr/prime257-h3/publication-priority/refresh-native.py
```

It writes a timestamped evidence file in this directory and returns nonzero if a response is invalid or an exact competing filing is observed. It records pending snapshot age and does not claim to inspect all batches. Also refresh canonical absence, the directly relevant batch file lists and any new PRs since the pending snapshot. Preserve exact stock acceptance and publishing ownership requirements.

`priority-summary.json` gives the compact result. `direct-pr-audit.json` records every query and all 91 initial PR file lists. `recent-pr-cache-gap-audit.json` records the 33 later direct PR inspections. The native JSON files preserve exact public response bodies and headers.

## Preserved ownership and attribution

Sibling H4's signed receipt **68946** is outside this H3 scope and must remain intact. Original W406 source blob `7763750253da0cb704521403e71e114c8b74fc1e`, SHA-256 `8ad5768976fa2ed123dd0e6cf7bc50d80488adcaa1528ca5bd054fbe722e927a`, and its original source commit `362ada8932856f92ca3e04ffb88347fb6307f43b` remain the provenance anchor. Preserve W406 and TheBarLab/W43/W36/W114 ancestral attribution in publication materials. This audit changed no proof, receipt, PR, claim, shared ledger, or workflow trigger.
