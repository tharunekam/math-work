# The unique 15-point optimizer has no 16-point extension at its price

For a normalized increasing B3 row cost means max(a_i/i³), with i starting at one. The primary 15-point optimization exhausted all 38,690 five-point prefixes and proved the finite value 154/243 by native enumeration (receipts/depth15-exhaustive.json). Its upper witness also passed pinned Lean.

Any row attaining this price has a ninth entry of 462. A tight coordinate yields 243a_i=154i³, so 9 divides i. The only such index in the first fifteen positions is nine. The pinned theorem DepthFifteen.only_tight_coordinate checks the complete finite implication.

If a 16-point row had cost at most 154/243, its first 15 entries would attain the depth-15 minimum and hence contain 462 in position nine. We can therefore preload 462 before choosing the earlier entries. The caps are strict before position nine and weak afterward. All caps before nine are the same under strict and weak inequalities. Every legal prefix leads to a unique path in this enumeration. The native extension test checks old triples against x plus every old pair, twice x plus every old element, and 3x. The last test is needed because 462 was inserted out of sorted order. Within each family, uniqueness follows from old B3. After cancelling a common x, a collision between the one-x and two-x families implies an old-pair collision with x plus an old element. Adding any old element produces a one-x collision against an old triple, which the verifier checked. Likewise, a collision between the one-x and three-x families reduces to an old pair equalling 2x and produces a detected two-x collision. The remaining two-x/three-x comparison requires x itself to be old, excluded by distinct coordinates.

Direct enumeration of unordered triple sums supplied all 58 lexicographically ordered first-three seeds. Six separate small complete domains compared the preloaded-anchor leaf counts with a scalar sorted enumerator. All 58 disjoint subtrees completed in 587.925 combined wall seconds on one shared CPU. The complete anchored counts by nominal depth are

| Depth | Compatible anchored prefixes |
|---:|---:|
| 3 | 58 |
| 4 | 1,125 |
| 5 | 28,289 |
| 6 | 692,224 |
| 7 | 9,613,988 |
| 8 | 15,226,433 |
| 9 | 15,226,433 |
| 10 | 24,828,315 |
| 11 | 12,092,541 |
| 12 | 960,917 |
| 13 | 11,523 |
| 14 | 26 |
| 15 | 1 |
| 16 | 0 |

The equal depth-eight and depth-nine counts reflect insertion of the already-preloaded anchor at its required rank. Depth fourteen has 26 *anchor-compatible* prefixes. Depth fifteen has exactly one row,

```
0 4 5 23 44 55 169 267 462 614 824 1056 1347 1719 2074
```

and depth sixteen is empty. Thus the depth-fifteen optimizer is unique and d₁₆>154/243. The next possible price on these sixteen integer coordinates is 1739/2744, and a kernel-verified 16-point row has cost 3175/4096. In particular,

    1739/2744 ≤ d₁₆ ≤ 3175/4096.

DepthSixteenNextPrice.lean proves the arithmetic rounding implication. DepthSixteenUpper.lean proves the upper witness has 816 distinct unordered triple sums and meets its claimed deadlines. The uniqueness and universal nonextension results use a native exhaustive checker.

## Reproduction

From a fresh temporary directory, copy classify_depth16_anchor.cpp and classify_depth16_anchor.py. With Python 3 and a C++17 compiler available, run

```sh
c++ -std=c++17 -O3 -Wall -Wextra classify_depth16_anchor.cpp -o classify_depth16_anchor
python classify_depth16_anchor.py
```

The driver saves depth16-anchor-progress.json atomically after every seed. It checks compiler, exact source and binary hashes, seed-pool digest, small-domain calibrations, level sizes, and every emitted 15- or 16-point witness. The published completed receipt is under receipts/ at commit 7b2fbc12c83cf367c7f38774a74da961cd685c77. Its timing and binary fingerprint correspond to the recorded Debian compiler. Rebuilding with another compiler can produce another valid binary fingerprint and timing.

## Improved 16-point upper bound

Optimizing with the five-point prefix 0,4,5,23,44 yielded the earlier upper bound 2498/3375 in 68,153,848 visits, recorded in commit 786dc7272f943b63c246b8682cdfc9bf488ab51b. A search of the different five-point prefix 0,4,7,22,68 visited another 9,257,067 nodes and yielded, in one-based order,

    0 4 7 22 68 81 179 291 438 555 962 1210 1600 1799 2482 3004

Its cost is attained at position fifteen, 2482/3375. All 816 sorted triples and all sixteen deadlines passed the pinned kernel in DepthSixteenImprovedUpper.lean. Combining this with the previous anchored lower computation gives

    1739/2744 ≤ d₁₆ ≤ 2482/3375.

The new upper bound and exact command are in receipts/depth16-improved-upper.json. The finite-search lower bound continues to use native enumeration.
