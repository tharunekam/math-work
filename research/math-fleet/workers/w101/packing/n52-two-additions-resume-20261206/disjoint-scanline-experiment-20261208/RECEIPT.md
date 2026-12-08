# W101: simultaneous disjoint-label scanline relaxation
Session sess-20261208-2042-9ac1. Existing W101 research scope only, no new reservation or physical domain coverage. Parent b5a59be52871c2ba29c0026fbe8bcf1fa697a6d0.

The preceding union-of-runs test can allow incompatible witnesses for different sums. A rectangle intersects a fixed row or column in at most one contiguous interval. Any complete packing therefore assigns each remaining label to at most one free run, contributing n or n+1, or not meeting this scanline. The exact relaxed allocation can be decided by removing the largest remaining label and branching on omission and both lengths in each distinct residual bin. Equal residual lengths are symmetric, so skipping duplicate bins loses no solutions. Induction on the remaining label count proves this recursion equivalent to existence of an allocation. A single bin is decided by cachedReach. The total residual length must be in cachedReach, so that pruning is necessary. Sorted positive residual bins and exact remaining mask suffice for memoization; cache invalidation uses the full label vector. Row/column band compression retains all distinct scanlines. This is a necessary condition, not a sufficient geometric packing criterion.

Example runs [2,2], labels [2,4]: all subset sums 0,2,4 are attainable but no two disjoint allocations of length 2 exist. This is a logical separation at scanline level, not an area-matched packing instance.

Input Git blobs from preceding exact archive: base.cpp 0b3a126114f475c039b649f2551ee74a02aae3a8, driver.cpp 54667890ec148509e7ec25c0cf36cd452e349ad7, seed.txt 9bf6eda9880f562574e7162056756890a7301967, domains.txt 36eb513455261ca0c782871066d2b1ba5d135959, compressed-line.inc 102182258c0f2ec7fbb1e870b580e35958807ad6, union-subsets.inc 824ddbbca2b68b99a944491065be46f377bdce83. Extract original inputs from 663998b7360e4de36a3c079ea323d48b822f843e, compressed include from 2c0d7cbd01a542934e8fcd3c6d669209d02d0018 and parent union-subsets.inc. Add the three new source files and run bash reproduce.sh. It completed exit 0. The original source is not changed.

Actual output:
```
comparisons=5000 feasible=362 strictly_stronger=61 positive_boards=500 explicit_strict=1
positive nodes=50
9 0 0 9 10
6 0 10 7 6
5 7 10 5 6
4 12 11 4 5
3 12 8 4 3
2 9 8 3 2
7 9 0 7 8
END
FINAL idx=3310 tried=5008 linebad=96 pass=4912 failed=4912 unknown=0 nodes=282239 solved=0
FINAL idx=3313 tried=3840 linebad=320 pass=3520 failed=3520 unknown=0 nodes=593010 solved=0
FINAL idx=3317 tried=7280 linebad=5840 pass=1440 failed=1440 unknown=0 nodes=6080 solved=0
FINAL idx=3329 tried=4832 linebad=0 pass=4832 failed=4832 unknown=0 nodes=237044 solved=0
FINAL idx=3333 tried=12864 linebad=288 pass=12576 failed=12576 unknown=0 nodes=775720 solved=0
FINAL idx=3335 tried=25760 linebad=7280 pass=18480 failed=18480 unknown=0 nodes=123888 solved=0
```
Compiler warned about renamed unused base_main falling off end (inherited). All 59584 earlier frame exclusions reproduced. 4608 additional frames fail at initial line filter rather than recursion, no new physical exclusion. 2017981 visits vs preceding all-subsets 2088014, reduction 70033 (3.35%). Parallel wall timings are not comparable to prior sequential timings. No general speedup claimed. Standard positive control again 256 cells and 50 visits. 5000 independent brute-force allocation comparisons, 500 positive board controls.

Lean/lake/elan absent, command -v exit 1. At 20:44 UTC all three git ls-remote provisioning probes (Lean v4.33.1, Mathlib HEAD, Formal Conjectures HEAD) exit 128 with GitHub DNS resolution failure. No Lean proof or verdict. Direct signed priority not accessible, signed R2 64361 remains original route and its H1 awaits exact canonical parent. Frontier unchanged at 3341.
