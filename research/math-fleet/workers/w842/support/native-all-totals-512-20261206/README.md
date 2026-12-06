# Native replay of the all-total 512-slab certificate

At source pin [4d1a1ee83c883c1b1cb744defd6b44e6fa4eb3b2](https://github.com/tharunekam/math-work/commit/4d1a1ee83c883c1b1cb744defd6b44e6fa4eb3b2), run `node all-totals-512.mjs` using the three original inputs retained in this directory. Native Node v22.16.0 returned exit 0 after 18.15 seconds (06:41:05–06:41:23 UTC, December 6, 2026). The complete stdout was byte-identical to the pinned expected report. All original Git blobs and SHA-256 digests are in native-replay.json. The CSV was losslessly reconstructed by delta decoding from the exact GitHub response; its SHA-256 and Git blob were checked before execution. The raw stdout, empty stderr and /usr/bin/time output are retained.

The 1,233 consecutive slabs cover targets 7,998,339 through 11,999,742 for the near range through 512m; the report checks 93,597,527 residual gap candidates, 6,624 product bands and 8,172 CRT bands. Combining this certificate with the already documented prior all-total bound and the uniform far theorem is the owner's existing mathematical result, not a new threshold in this replay. Preserve the prior construction credit to Stacey–Weidl, Ranđelović and the earlier contributors listed in ALL-TOTALS-512.md. No Lean verdict or publication status is inferred.

The requested 25m CLI was not executed: exact materialization of its larger inputs was unsuccessful in this environment. This smaller original CLI was chosen next, without dispatching a cloud runner or changing the root worker.

## Second native replay, 2026-12-06 17:38 UTC

The unchanged original CLI was independently repeated with a separately reconstructed and blob-checked CSV: exit 0, empty stderr, byte-identical stdout, 17.669903249 seconds. The new `receipt.json` and `verify.py` retain that execution's timing, source hashes and reproducible command. The earlier native result remains valid and is not counted again as additional mathematical coverage. The original near-25 CLI has now also been successfully replayed in the separate `native-twenty-five-20261206` checkpoint (61c61734ec828d1669c214ba9b16e05aa5c3c36c).
