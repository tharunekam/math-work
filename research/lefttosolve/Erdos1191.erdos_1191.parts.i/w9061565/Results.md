# Erdős 1191(i) research results

The upstream assertion is that the counting function of every infinite Sidon set of natural numbers has zero lower limit after multiplication by `sqrt(log x / x)`. It remains open on this branch.

For an increasing finite Sidon ruler whose first mark has index zero, let `d(H)` be the minimum, over all rulers with at least `2^H + 1` marks, of the maximum of `a[2^k] / ((k+1) * 4^k)` for `0 ≤ k ≤ H`. W69 established the relation between unbounded growth of this finite optimum and the upstream problem. Each explicit ruler supplies an upper bound.

| H | Marks | Previous worker upper bound | New upper bound | Binding index k | Distinct unordered sums, including doubles |
|---|---:|---:|---:|---:|---:|
| 11 | 2,049 | 352937/294912 | 149/128 | 3 | 2,100,225 |
| 12 | 4,097 | 45055/28672 | 2042241/1310720 | 9 | 8,394,753 |

The files in [finite](finite) include both integer lists, their reconstruction parameters, two independent enumeration methods, and collision certificates. These commands independently check the stated bounds and every unordered sum from this directory.

```sh
node verify-sums.cjs finite/h11.txt 149 128 11
node verify-sums.cjs finite/h12.txt 2042241 1310720 12
```

## Which gap changes can improve the first ruler?

Only scale three attains 149/128, at mark 8 with value 298. A positive shortening of one gap can reduce this mark in 290 order-preserving ways. Every one gives different unordered pairs with equal sums. The theorem `H11Obstruction.ordered_improvement_has_collision` verifies the claim for the embedded ruler.

There are exactly 16,979,676,983 order-preserving choices that shorten two distinct gaps and reduce mark 8. `H11TwoCut.two_shift_sum_collision` proves that every such choice creates a collision between different unordered pairs of numerical values. `H11TwoCutCount.cardinality` counts the dependent type of legal choices. Most second cut positions are covered by reusing a first-cut collision across an entire interval. The remaining 71 positions across all first cuts require 2,572 explicit second shifts. The independent checks reconstruct these classifications by different methods.

## How many original marks must change to lower mark 8?

The exact minimum is **50** when later coordinates can be freely replaced and the set retains its original size. A lower ninth mark requires a new natural number `x < 298`. There are 290 candidates outside the original ruler. For each candidate the certificate supplies 50 equations involving `x` whose original summands are pairwise disjoint across the equations. Every Sidon repair must delete an original summand from each equation. This argument also allows other marks to be inserted simultaneously.

Sharpness is witnessed at `x = 202`. The 50 listed deletions preserve all eight earlier marks. Adding 202 yields a 2,000-mark Sidon ruler with ninth mark 202. The independent verifier checks all 2,001,000 unordered sums of the edited ruler. To restore cardinality, append 49 marks, each greater than twice the previous maximum and greater than all original marks. Each such step preserves the Sidon property. The construction only optimizes the ninth mark. With these particular retained marks, all 1,475 possible additions needed to repair the old rank-16 cap at 1,490 already cause a collision.

The generating program uses NumPy. The following independent verification uses the Python standard library and the explicit integer certificates.

```sh
cd finite
python h11-insertion-check.py h11.txt h11-insertion-packing.csv h11-insertion-delete.txt
python h11-repair-saturation.py
```

[Disjoint collision rows](finite/h11-insertion-packing.csv) · [Deletion witness](finite/h11-insertion-delete.txt) · [Numerical verification](finite/h11-insertion-receipt.json) · [Rank-16 obstruction](finite/h11-repair-saturation-receipt.json)

## Which prefixes extend indefinitely?

For every fixed integer cap coefficient D and initial length m, `RankPrefixStabilization.projected_sets_stabilize` proves the existence of one finite horizon beyond which every admissible m-prefix extends to an infinite Sidon ruler under the same dyadic caps. Different completions may change every later coordinate. The proof extends W69's compactness argument and gives no numerical bound on the stabilization horizon. Proving that for each D a finite horizon admits no ruler remains the missing step.

[Lean sources for the two-cut proof](finite/H11TwoCutValues.lean) · [Exact cardinality](finite/H11TwoCutCount.lean) · [Prefix extension](RankPrefixStabilization.lean) · [Compatibility audit](verification/two-cut-web-lean.json) · [Initial research notes and prior work](Research.md)
