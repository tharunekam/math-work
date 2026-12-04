# Bounded clause-derived prefix pilot

This packet freshly compiles 19 modules and audits 116 named helper theorems. The 108 dependency reports have accepted evidence from fast-cover run 47418730806; eight reports are new. The clause-derived wrapper must pass its own Lean compilation before its dependent row bridge and probes can pass.

The accepted fast-cover run checked four covers, one conflict and one tile-hole row. Its zero-based indices were 0, 1, 3, 7, 23 and 23484, displayed as original rows 1, 2, 4, 8, 24 and 23485. The single-cover module took 9.409 seconds and the five-row module, containing three covers, took 11.411 seconds. All recorded memory.events were zero. That run did not record peak RSS, so it establishes no two-worker memory headroom.

For clarity, the older failed FirstProbe was a mixed first-16-row module: two covers, ten conflicts and four tile-hole clauses. It was not a sixteen-cover batch.

## The three measured blocks

All intervals below use zero-based indices and exclude the upper endpoint.

| Block | Interval | Displayed original rows | Rows | Covers | Conflicts | Tile-hole |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Cover-dense | [60, 171) | 61–171 | 111 | 3 | 84 | 24 |
| Interior representative | [28848, 29104) | 28849–29104 | 256 | 3 | 225 | 28 |
| Exterior representative | [53424, 53680) | 53425–53680 | 256 | 0 | 256 | 0 |

These are three independent bounded kernel reductions. Each scan certificate also has a physical theorem for any official IsPacking 35 F and any valuation agreeing with the physical valuation below 1442. The only semantic gate for the clause-derived candidate remains fastCheck_sound. No external Lean witness trie or input-CNF satisfaction premise is introduced.

The pilot checks 623 indices. The exterior block includes 165 exterior-only conflict occurrences; the interior representative includes another two. Complete five-cell footprints are used throughout.

## Complete interval plan

The pinned plan partitions all 53,840 original incidence rows into 215 contiguous, disjoint intervals. Each contains at most 256 rows and three covers. The plan totals 289 covers, 48,431 conflicts and 5,120 tile-hole clauses, preserving all 1,044 distinct exterior-only tile pairs and their 1,400 row occurrences.

The generator replays every archived prefix clause to construct and verify this partition. The interval plan is a preparation artifact, not a complete Lean prefix proof. This packet emits and checks only the three selected intervals. Full-scan execution stays disabled. A later complete certificate must include a closed kernel scan for every interval and join all 215 scans with CatalogRupCore.scan_append.

## Runtime bounds and RSS evidence

Compilation remains serial in the network-disabled 6 GiB / 2 CPU container with Lean -j1. Each module has a 180-second cap, except the unchanged 240-second incidence cap. The total source budget is 1,320 seconds, followed by 180 seconds reserved for the audit.

The process monitor is adapted from the accepted RUP atomic-pilot runner ca65ba6767034f374625dc414078cd8680e841d5. It samples /proc/<lean-pid>/status VmHWM every 0.2 seconds and aborts a process above 6,000,000 KiB, using SIGTERM and then SIGKILL after two seconds if needed. Failed or stopped object files are quarantined. The receipt requires valid RSS measurements for all three pilot scans. A peak after the final sample may be missed, so cgroup events and the container memory limit remain independent checks.

No helper objects are reused. Historical artifacts provide source provenance only. Source hashes, imports, theorem inventories, the generated input table, and the regenerated interval plan and probe sources are checked before compiling. The final receipt stays unsuccessful after any module, audit, source or measurement failure.

## Guard-only retry

Version 1 stopped the previously accepted Geometry35 and Component35Review dependencies during broad imports: their observed VmHWM values were 5,420,428 and 5,393,724 KiB. Both were terminated by the 4,500,000-KiB process guard, with no Lean errors and no container OOM events. Every new wrapper, bridge and block proof was consequently skipped. This supplies no evidence about block granularity.

Version 2 changes the process guard to 6,000,000 KiB, below the unchanged 6-GiB hard container limit of 6,291,456 KiB. All 19 Lean source hashes, all three intervals, the 180-second probe caps and serial execution are unchanged. The prior failed receipt is preserved as prior-pilot-receipt.json.

## Status

The new clause wrapper, generic row bridge and three block certificates are uncompiled at preparation. The full prefix, suffix binding, complete RUP replay, final A214294 proof, official verdict and publication readiness require their own accepted evidence. No full-scan workflow is included here.
