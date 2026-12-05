# Independent depth-15 verification at the strict bound 154/243

For a normalized increasing B3 row, the cost is the maximum of its one-indexed values a_i/i³. The optimizer examined 38,690 five-term seeds and 5,435,374,809 prefixes (including the opening local computation). It found the following row of cost 154/243.

```
0 4 5 23 44 55 169 267 462 614 824 1056 1347 1719 2074
```

The row has 680 different unordered triple sums. Every row attaining this optimum has ninth coordinate 462. For an attaining index i, 243 divides i³ because 154 and 243 are coprime. Hence nine divides i, and nine is the only multiple among the first 15 positive indices.

## The independent extension test

Let A be the old B3 row, x greater than its maximum, P all pair sums from A with repetition, and D all positive differences of A. A collision between an old triple and a triple with one x occurs precisely when x=e+(u−v) for e in A and u,v in P. Since x>e, the difference is positive. An old triple collides with a triple containing two copies of x precisely when 2x=u+d for u in P and d in D. This follows by rearranging 2x+e=u+f, where f>e because 2x exceeds every old pair sum.

Equality between sums containing respectively one x and two x cancels to x+e=u with e in A and u in P. Adding any old term produces a collision of the first type. The sum 3x exceeds every sum with an old term. Within each class, uniqueness follows from the old B3 condition and its B2 consequence. The empty row and normalization are handled directly. This verifier does not store or look up old triple sums.

The strict integer caps are

```
0 5 17 40 79 136 217 324 461 633 843 1095 1392 1738 2138
```

For each index i the cap equals floor((154i³−1)/243). A separate direct enumeration of unordered triple sums supplies the 28,289 legal strict five-term prefixes in lexicographic order. The independent checker passes six small full-level calibrations and twelve sampled seed subtrees. All four disjoint hosted ranges completed, including the opening 48 local seeds in shard zero. The independent replay visited 2,884,996,279 prefixes at depths 5–15, or **2,884,997,469** when counting the root and levels 1–4. It found 1,975 depth-14 rows and zero depth-15 rows. The 15-point row above passes the pinned upstream NtupleCondition signature check, hence the exact finite optimum is 154/243. The exhaustive lower bound uses two independently implemented native methods.

The exact level sizes at depths 0–15 are

    1, 1, 5, 58, 1125, 28289, 692224, 13208241, 149126095, 747254770, 1285189815, 625212934, 63296056, 985880, 1975, 0

The checked aggregate is receipts/depth15-independent-complete.json. The original tally code was also replayed locally on immutable source/checkpoint snapshot c50ee3a100c1a5d40b7f13f1c7c78b5d0621940f, with repository I/O redirected to those exact snapshot files, independently reconstructing the pool hash, checking all four continuity boundaries and repeating the upper-witness test. The core insertion rule used by the optimizer has an independent pinned-kernel proof in FrontierInsertionIff.lean (commit 04c96f80225def287f1e87cef3951e108aa150ca). The billions of search visits were executed natively.

## Reproduction

Run from the repository root.

```sh
p=research/lefttosolve/Erdos41.erdos_41
c++ -std=c++17 -O3 -Wall -Wextra "$p/depth15_pair_replay.cpp" -o depth15_pair_replay
python "$p/depth15_strict_hosted.py" --calibrate
./depth15_pair_replay 15 154 243 1 0 1 5 26 61
```

The five trailing arguments fix a normalized prefix. Omitting them selects the whole search. The plan file fixes the four ranges and the SHA-256 hashes of the native verifier and the orchestration sources.

The optimizer run is https://github.com/tharunekam/math-work/actions/runs/47496292885. Its aggregated receipt is receipts/depth15-exhaustive.json at 9372f517e100f3dc4c0a0e407debdbbe3418e196. The separate strict verifier runs at https://github.com/tharunekam/math-work/actions/runs/47499924933. Both lower-bound computations use native code. A separate pinned Lean run checks the finite attaining row, its 15 cubic inequalities and the original NtupleCondition signature at https://github.com/tharunekam/math-work/actions/runs/47501726016. The infinite conjecture remains open.
