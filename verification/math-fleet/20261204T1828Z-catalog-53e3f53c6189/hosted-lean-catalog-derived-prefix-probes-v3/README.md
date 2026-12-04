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

## Runtime bounds and charged-memory evidence

Compilation remains serial in the network-disabled 6 GiB / 2 CPU container with Lean -j1. Each module has a 180-second cap, except the unchanged 240-second incidence cap. The total source budget is 1,320 seconds, followed by 180 seconds reserved for the audit.

Version 3 enforces a soft limit using the container's cgroup v2 memory.current value, in bytes. The threshold is 5,900,000 KiB = 6,041,600,000 bytes, below the unchanged memory.max limit of 6,442,450,944 bytes. Docker explicitly uses a private cgroup namespace. Before Lean compilation, the driver requires namespace membership 0::/, one cgroup2 mount at /sys/fs/cgroup exposing that namespace root, the exact numeric memory.max, a readable numeric memory.current, and valid memory.events. Missing, malformed or mismatched required measurements fail closed; process RSS is never a fallback.

The monitor samples charged memory before, during (every 0.2 seconds), and after each process, validating memory.max with each sample. It records the maximum observed charged bytes and all pre/post memory.events. VmHWM and RssAnon remain optional process diagnostics; neither triggers a memory stop. The sampled maximum may miss spikes between samples. The 6-GiB hard limit remains independently enforced by Docker. No concurrent-worker headroom is inferred.

A charged-memory stop sends SIGTERM to the process group, then SIGKILL after two seconds if necessary. Failed or stopped object files are quarantined. The receipt requires the pinned monitor mode, exact limits, valid charged-memory samples, and no stop event for all three pilot scans. The namespace validation is included in the artifact and the receipt.

No helper objects are reused. Historical artifacts provide source provenance only. Source hashes, imports, theorem inventories, the generated input table, and the regenerated interval plan and probe sources are checked before compiling. The final receipt stays unsuccessful after any module, audit, source or required-measurement failure.

The Linux cgroup v2 documentation defines memory.current as the memory charged to the cgroup and its descendants, and memory interface amounts in bytes. Docker documents --cgroupns=private as a private cgroup namespace. These interfaces are checked at runtime, not inferred from a successful host-side preflight:

- https://www.kernel.org/doc/html/latest/admin-guide/cgroup-v2.html#memory-interface-files
- https://docs.docker.com/reference/cli/docker/container/run/

## Two preserved failed pilots

Version 1 (run 47423807134) stopped the previously accepted Geometry35 and Component35Review dependencies at observed VmHWM values of 5,420,428 and 5,393,724 KiB, above its 4,500,000-KiB process guard. Version 2 (run 47425535031) stopped the same imports at 6,342,984 and 6,605,784 KiB, above its 6,000,000-KiB process guard. Both had no Lean errors and no cgroup max/OOM events. Every new wrapper, bridge and block proof was consequently skipped. These runs supplied no evidence about proof batch granularity, and neither measured memory.current.

Both original failed receipts are preserved as prior-pilot-v1-receipt.json and prior-pilot-v2-receipt.json. Version 3 changes the monitoring metric and validation only. All 19 Lean source hashes, all three intervals, the 180-second probe caps, serial execution, and hard container limit remain unchanged.

## Status

The new clause wrapper, generic row bridge and three block certificates are uncompiled at preparation. The full prefix, final catalog composition, final A214294 proof, official verdict and publication readiness require their own accepted evidence. Separately accepted suffix and RUP results do not certify this prefix. No full-scan workflow is included here.
