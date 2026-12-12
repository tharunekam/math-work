# Original ced9 H3 full-grid run: authenticated partial completion

Session `sess-20261211-2242-f2f3` dispatched and authenticated the unchanged ced9 packet. Original source, certificates, mathematical decomposition and assembly credit remain with `sess-20261211-2240-ced9`.

## Final result

[Run 48903108619](https://github.com/tharunekam/math-work/actions/runs/48903108619), attempt 1, completed with workflow conclusion `failure`. The unchanged original collector also exits 1 because the requested 842-test scope is incomplete. It authenticates 527 exact original Boolean tests and records 315 failed tests.

| Mode | Authenticated exact tests | Failed at RSS guard | Requested |
| --- | ---: | ---: | ---: |
| Ordinary | 515 | 257 | 772 |
| Six-hole | 12 | 58 | 70 |
| Total | 527 | 315 | 842 |

The accepted and failed index sets are disjoint and cover all 842 requested rows. The preserved evidence contains 527 row-module replays, 24 shard-local replays of the original common base, and 527 exact-type guard replays, with the original kernel and axiom checks. The independent review reran the unchanged collector, without rerunning Lean, and reproduced byte-identical result JSON and complete stdout/stderr.

All 315 failures have the same measured cause: the harness terminated the **compile** command after its 3500 MiB RSS limit was exceeded. Every record has `memory_limit_hit=true`, `timed_out=false`, exit code `-15`, and empty compiler stdout/stderr. No distinct failure cause or mathematical counterexample was established. Full indexed failure command records are in `final-failures.json`; complete source identities and dispositions are in `final-inventory.json`.

The original packet excludes 80 previously checked exact tests. Including those exclusions yields 607 of 922 original exact tests covered, with 315 remaining. This is not a proof of the entire H3 theorem, and there is no stock-checker or upstream-submission verdict.

## Immutable identities

- Source commit: `61fa3e91347285df3e135ed9ecc204f34b9a0f56`.
- Activation commit: `9eee0c6a668a7fce60dcb20dd825661bd184fa5c`.
- Source manifest SHA256: `bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04`.
- Request SHA256: `d555537ab9bc18832842e6badd56e0614680971aee244bf5ff28979d938e2357`.
- Original harness SHA256: `edc1a7def0265141d1aa27c6a5b3159e842890af9d3bb407d96e250808d98045`.
- Original collector SHA256: `6df59e4a82a6ee77da739be336e4140a456b167dafebb124b602f01d751a88b8`.

## Complete artifact preservation

The completed run exposes 96 checkpoint artifacts, one for each of 24 shards and four blocks. All 96 API ZIP identities, transfer digests, original compressed tarballs and embedded run/source/request/harness bindings were authenticated. The retained tarballs total 98,631,972 bytes. API run, job and artifact pages are preserved under the `final-*` filenames; each checkpoint has a separate `transfers/<artifact-id>.json` receipt.

The first 12 raw tarballs and first 120 accepted tests were committed in `d3274f767014dfb1bf93bd456a5f4cb7e3579481`. The remaining 84 raw tarballs total 58,364,345 bytes and contribute 407 newly authenticated tests. Of these delta archives, 59 contain accepted rows and 25 contain only failure evidence. `binary-delta-manifest.json` records exact paths and original-byte hashes. `binary-upload-delta-manifest.json` records the matching returned Git blob IDs for all 84 uploads; the uploader changed no Git reference. The final publication manifest excludes the already committed first 12 archives and temporary upload checkpoints.

## Reproduction

Use a clean checkout of the exact source commit above as `PINNED_INPUT`. From this directory, run the unchanged collector with the exact saved request and all 96 original tarballs:

```sh
python3 -I ../original-harness/collect.py \
  --request ../activation-request.json \
  --input "$PINNED_INPUT" \
  --artifacts bundles \
  --out /tmp/h3-original-grid-collector.json
```

The expected result is exit code 1, 527 accepted rows, 315 failed rows, and no whole-H3 or stock verdict. `collect-final-receipt.json` preserves the actual command, its working directory, timing and full-stream hashes. `final-independent-review.json` records independent byte-for-byte reproduction and all 96 archive rehashes. No original source, certificate, budget, harness or collector was changed for this run.
