# Oblong packing certificate

The remaining hypothesis asks for integer coordinates, orientations and square labels for the first N oblongs. Every square must have even positive side, exact total tile area and disjoint interiors. Its sibling H1 is available on canonical main. A solution closes the root.

The archived public search excludes N through 25, including all 7,052 candidate inventories for the two sides 40 and 60 at N = 24. The source also excludes the split (58, 134) at N = 39. The latest group returned its paired-rectangle search with no certificate. Work here targets multiple complete squares with distinct tile inventories and reconstructions from an explicit dissection. A checkable certificate must list each piece exactly once and pass complete cell coverage as well as Lean.

## December 5 construction and search

At $N=51$, the total area is $126^2+176^2=46{,}852$. Three distinct inventories now have coordinates covering the complete 126-square. Each layout passed an independent cell-by-cell check. The remaining task for each is to tile the 176-square with the exact complementary inventory. [Three verified layouts](https://github.com/tharunekam/math-work/blob/fd7dd7d718b971ba48b2d61dc3bc005ff60ba384/research/math-fleet/workers/w101/packing/n51-diagonal/three-square-inventories.json)

For the first layout, the complement has 27 tiles. The smallest is 3 by 4 and every side of every other tile is at least 11. This forces its four neighbors into one of two cyclic orders. The first ten million search nodes found no complement. [Neighbor geometry and search limit](https://github.com/tharunekam/math-work/blob/f94722d5405f1f4eed7a2c10b5e2a095f5df82ad/research/math-fleet/workers/w101/packing/prefix-macro/isolated-three-complement.json)

Any square using labels at most 52 must include a label at most 31. An exhaustive search considered every subset of labels 32 through 52 with square area and eliminated all 3,715 that passed the line-length checks. A separate search exhausted 229 two-square cases with a prescribed rectangle containing an entire prefix. [Label-interval certificate](https://github.com/tharunekam/math-work/blob/61a9b1ef28c30605b35f4c56c3b05af581e7dc0a/research/math-fleet/workers/w101/packing/prefix-macro/labels-32-52.json) · [Prefix-rectangle certificate](https://github.com/tharunekam/math-work/blob/fb51996f0e50721293004b0b0814ae7541104982/research/math-fleet/workers/w101/packing/prefix-macro/coverage.json)

On December 5 at 09:20 UTC, the official desk assigned the exact H2 lead to `math-fleet-w101` with zero other participants. The proof path had no competing signed or pending receipt. The unrestricted tiling problem remains open.
