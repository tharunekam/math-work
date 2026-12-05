# Native-host census and the support 27 branch

This directory concerns the 2,187-point translation specimen numbered 323 in W102. A native host is a vector plane required to contain an original long line. Each original signed host has a persistent identifier given by its support index and its one-based ordinal. The base catalogue has 36 required supports and 167,076 original signed hosts.

## Reproducing the unconditioned pencil calculations

The catalogue, original support masks and the five short-direction equivalences appear in `native-short-equivalences-and-1996.json` at `0f417bf51f6c1bf69c06e742883ba35b2c4a41b9`. The independent script `verify-native-equivalences.py` at `ce7bfcccea79e9d5a4ec6f3eadaaa342693b68b6` reconstructs the entire original domain. This baseline leaves 70,724 hosts after the D(1297)=1996 obstruction.

The four `short-domain/bare-physical-flags-*.json` shards at `fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b` record necessary membership of physical points in the 3,481 mandatory fragment planes. Their combined SHA-256 is `ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0`. The pencil search at `7aee575dc0e61ecf25ec9fa22ae47c661cd61603` and the independent Python verifier at `8957dc1deab7a32228657bee439ddf2ad73c1c1b` use these physical incidences.

For each completed support, `native-supportN-pencil-complete.json` names its per-range receipts, all excluded original host IDs and the previous cumulative proof record. For an incomplete support, the `native-supportN-pencil-ssss-eeee.json` files cover half-open intervals in the ordered list that survived the baseline. The first entry of `ids` gives the original signed ordinal of the first candidate in the interval. Future workers should consult both the complete receipt and the range records before scheduling. Completed committed ranges are reusable. A positive result from this screen means only that the specific pencil contradictions were absent.

From the directory containing the programs, one individual interval can be replayed with

```sh
node native-pencil-batch.mjs native-short-equivalences-and-1996.json /path/to/short-domain SUPPORT START END output.json
```

The resulting evidence records every signed join and every fragment or vector-host inclusion used in a contradiction. A plane through a three-point line has exactly 24 additional points. An off-line component of 25 points contradicts the plane size. A pair of contradictory membership values on one such component gives a second test.

## The constructive branch starting from native host 27/10

The original support-27 signed ordinal 10 passes the unconditional one-host screen. Its iterated point-incidence ledger stabilizes with 18,443 inside points and 553,943 exterior points. The complete raw SHA-256 is `69e2de41c65c2af1c0fb6bb33ba7d3158caf9ffbbaa1fbd6bfc8e6dc12d0120e`. The other original support with the smallest surviving domain is 19, with 215 singly eligible candidates as recorded at `1f2ee5f435acd752225da36dd1cdf51ae3137d42`.

All 215 have been checked by the next physical pencil screen. The immutable receipt at `031a3b9a5d5510dd91a60a25a5c91a6cb098456e` names the 59 obstructions and 156 candidates needing stronger tests. Of the latter, 19/147 is excluded by exhaustion of its compulsory support 29. Its complete record `native-27-10-19-147-complete-obstruction.json` at `0ab7cdb4438b39a3eed6183794ee300e2a1bb54c` includes all 704 exclusions. The new `native-27-10-deep-19-sss-eee.json` records cover consecutive, disjoint intervals of the remaining 155 candidates in their original order. They record the complete list of support-29 options admitted by each pair-specific ledger and individual evidence when this list has at most three entries.

The source `native-conditional-closure.mjs` at `75683ed82ef846e5c38fdff4241b32134a904ddf` and the two-host continuation at `0f6648abcba72cd4975237be2f65841cf1b8a1b5` reconstruct the successive signed pencils. The C++ implementation `native-pencil-stage-replay.cpp` and the Python proof checker `check-complete-root-27-10-19-147.py` provide an independent path to the two-host exhaustion. The signed native row exporter is at `7bf2bb05084106ae0ba3f9ae070e573836911393`.

These results depend on this marked translation specimen. The registered general existence problem remains open.
