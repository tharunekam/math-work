# Resource estimates for checking the literal 2,049-mark witness

The exact Lean 4.33.1 kernel source is [type_checker.cpp at 819816b](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/type_checker.cpp). Lines 677–689 evaluate a literal left shift through `lean_nat_shiftl`. Lines 717–730 dispatch natural multiplication, AND, OR and the shifts directly. Lines 31–36 and 1319 set the default per-numeral limit to 128 MiB. Lines 754–767 memoize reduced numerals in the weak-head-normal-form cache. These statements describe kernel reduction of literal arguments; they require no native-evaluation axiom.

The reflected scan in W96BitCertificate.lean has 2,048 transitions on D2-H11.json. The largest mask spans 12,576,834 bytes. Summing just one mask's byte width over all 2,049 prefixes gives 6,917,994,976 bytes, before intermediate AND/OR results, caches, Lean expression metadata or repeated reductions. The per-numeral cap permits the full mask. A monolithic evaluation has no verified resource bound from this calculation.

## Why simple index checkpoints retain large state

Literal checkpoints every 64 marks require 33 boundary states. With two masks per state and two hex digits per byte, direct dense hexadecimal encoding would occupy approximately 483 MiB before source syntax. Declaring states as unevaluated expressions makes source smaller but can force expensive recomputation when later declarations unfold them. These estimates concern dense encodings; the marks and difference constraints have shorter descriptions.

## Checking independent intervals of positive differences

Let M be the last mark. Build a table representing the occupied bit positions M−a for every listed mark a. Store it in fixed-length low-to-high chunks of K bits. A soundness proof only needs the table to cover every actual mark. Build the sparse table from one offset term per mark or prove its coverage from those offsets.

For L=1+jK and a mark b≥L, the K-bit extraction starting at table position M−b+L contains a bit at index d−L whenever b−a=d lies in [L,L+K). A window of K bits touches at most two adjacent table chunks. Check that this extraction has zero bitwise AND with the running used mask for this interval, then OR it in. Marks b<L contribute no positive difference in the interval. Within a fixed row b, a difference determines a. Across two distinct rows, the AND check prevents any repetition. Establish the row and table invariants once, check each interval independently, and combine the interval results by Euclidean division of any putative positive difference.

For K=262,144 there are 384 intervals and 212,213 upper-mark/interval pairs with b≥L. Each table chunk uses at most 32 KiB, and a two-chunk intermediate requires at most 64 KiB. The short source file may generate 384 independent interval declarations without serializing any large running-mask state. Per-interval peak consumption and elapsed time require measurement. Start by checking the generic theorem and small literal examples, then progressively larger prefix pilots under fixed maximum resident memory and elapsed time. No full-witness kernel run is asserted here.
