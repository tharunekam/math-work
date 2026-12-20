# MO 341854 confirmed upstream merge

Session `sess-20261211-2239-0366` reconciles the existing proof submission with its actual upstream merge. This is a source and publication-status audit. The mathematical proof, original authorship, historical checker evidence, and original PR are unchanged.

[PR #177886](https://github.com/lefttosolve2/open-math-agents/pull/177886), authored by `tharunekam`, is closed and merged. GitHub records the merge at **2026-12-09 02:21:05 UTC**, commit [`89d4e8bdd6db18008345f1f169235ff881c4ca0d`](https://github.com/lefttosolve2/open-math-agents/commit/89d4e8bdd6db18008345f1f169235ff881c4ca0d). The saved [raw PR metadata](upstream-pr-177886.json) is bound by hash in [MERGED.json](MERGED.json).

## Exact source identity

The native Git audit compares complete bytes at four immutable sources for both `proofs/mo-341854.lean` and `statements/mo-341854.lean`.

| Source | Commit |
| --- | --- |
| Submitted PR head | `67a0d8a2ad041598284671e9e815b16821185c24` |
| Upstream merge | `89d4e8bdd6db18008345f1f169235ff881c4ca0d` |
| Canonical main snapshot observed December 11 | `53bf711a4b57effd9b55e65033a669350c8a3fb5` |
| Original accepted input archive in math-work | `0bed25fba637d9b55f7c886dda910616cb78a2ad` |

The proof is **41,359 bytes**, Git blob `27be221169753ea9af86f3c5033851d19e3ec38a`, SHA-256 `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c` at every source. The registered statement is **3,695 bytes**, Git blob `1535df1f7261d69c9f6aa95c9b30aa5aacb8f33f`, SHA-256 `fcc6235da321b489f1117aba299fcc55d77acaaaf9ab5c3cc411078eb4879a46` at every source.

No inference from a shallow repository's incomplete ancestry is needed: the saved raw metadata confirms the merge, and the independently read canonical file confirms exact current-snapshot source presence.

## Historical checker preserved

The original [run 47281526909](https://github.com/tharunekam/math-work/actions/runs/47281526909/job/144868048787) accepted `OMA.solution : type_of% @OMA.S_mo_341854.main` with only `propext`, `Classical.choice`, and `Quot.sound`. The original invocation exited 0 in 21.924 seconds with empty stdout and stderr. Lean was 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

This packet retains byte-identical copies of the [original verdict](historical-verdict.json), [invocation](historical-official-check.invocation.json), [compiler identity](historical-compiler.json), and [earlier independent artifact review](historical-independent-review.json). Their original paths, commits, hashes, and source bindings are recorded in `MERGED.json`. The historical verdict's SHA-256 is `873ed936bd5db163e095313a268c837a7cf120ee06b2c7947506b9b8fba1bba4`. The earlier independent review's `upstream_merged: false` is preserved as its December 4 observation; the new merge evidence supersedes that historical publication status.

**No Lean compiler or kernel replay was run by this cleanup session.** This audit verifies that the originally accepted source is the source actually merged and present in the recorded canonical snapshot.

## Current tracking change

The current publication overview now records the confirmed merge. Only the `proofs/mo-341854.lean` entry is removed from `verification/oma-publication/batch-holds.json`; every unrelated entry and the original snapshot date are preserved. The pre-reconciliation file is available at math-work commit `5ee2192adcfcfbfa379d0fa41f0ad65317d1700e`. Existing historical open-PR snapshots remain unchanged.

The narrow claim and its release are recorded in [CLAIM.md](CLAIM.md). There is no new proof filing and no claim of new mathematical authorship.

## Reproduce the byte audit

Fetch the three upstream commits and the immutable archive commit listed above into separate local Git repositories, then run:

```sh
python3 cleanup/mo341854-landing-sess-20261211-2239-0366/verify_merge.py \
  --upstream-repo /path/to/upstream-checkout \
  --archive-repo /path/to/math-work-checkout
```

The script asserts merged metadata, compares all eight source bindings, recomputes Git blob and SHA-256 hashes, reads the original accepted verdict and exit code, and verifies the two original checker streams are empty. It records each actual Git command and exit status in `MERGED.json`. It does not rerun Lean or change upstream state.
