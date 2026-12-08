# Transpositions from both original-table searches

The [signed search](split-result.json) and the [paired-product search](../square-additive/pair-products/pair-products-result.json) each returned 20 additional rational rows meeting exactly four columns of an original Urpala–Egense table. Eighteen rows occur in both receipts. The two paired-product additions meet columns 1, 2, 4 and 5, with columns numbered from zero.

| Original table | Additional rational offset | Transposed grid | Primitive roots used as column labels after squaring |
| --- | --- | --- | --- |
| 12 | $-70233951744/49$ | 452 | 6330, 22974, 47670, 77105, 217245 |
| 61 | $45225769161439485964800000/408565369$ | 453 | 509367600, 1301717200, 2162629296, 3406395825, 11429031600 |

The driver starts with the 426 five-column subgrids of the original tables and the 26 shapes in the [signed transposition closure](transpose-final.json). It adds all new paired-product transposes and every five-row choice when two or more additional four-cell rows share a quartet. Every previously unseen five-column shape is searched by both the signed-root and paired-product algorithms. Matching affine shapes are identified only if the positive scale is itself a rational square.

The two new grids exhaust the additional affine-square classes. On grids 452 and 453 the signed solver tested 51,935,864 divisor ratios, recovered 495 independently enumerated control points with denominator at most 40, and obtained 441 three-cell and four four-cell additional rows. The paired-product solver found exactly the same four four-cell rows on those two grids. Their four individual transpositions and eight choices incorporating both extra rows all return to original-table shapes.

Across the full 28 transposed grids, the product search processed 140 quartets, 132,535,940 divisors, 56,475,918 admissible factor pairs and 1,478 two-square survivors. It recovered all 112 known full rows and 53 additional rows meeting four labels. None of the additional rows met five. The independent checker validated 454 inequivalent shapes, 77 individual transitions and all 88 possible pooled transitions. The first 26 per-grid counts and their 49 product transitions agree exactly with the independently generated [first pass](transpose-products-pooled.json).

The [combined receipt](transpose-products-combined.json) has SHA-256 `8b77592393b87d78c7d03338e2e15040622e8e427984f82f20cf8606734ee944`. The rational coverage for a fifth row applies on each fixed, normalized grid when the effective common denominator has at most four distinct prime divisors, as detailed in the [paired-product argument](transposed-products.md). The unrestricted square-additive problem remains open in this packet.

The command below streams the positive divisors of each factored difference product. It divides its pairwise coprime prime-power factors between two groups, expands the small groups separately and visits their Cartesian product. Unique factorization gives each divisor exactly once. This avoids allocating a list of 36,495,360 Python integers on one quartet of grid 453. Positive and degenerate controls from the shared product solver run before the grid search.

```sh
git show 9679f891cb8eeecab836e40d335ea650263610c1:research/square-additive/pair-products/pair_products.py > recorded_pair_products.py
g++ -O3 -std=c++17 -Wall -Wextra -Werror split_pairs.cpp -o split_pairs
python3 transpose_products.py --stream-divisors --engine ./split_pairs \
  --solver ./recorded_pair_products.py \
  --original-products ../square-additive/pair-products/pair-products-result.json \
  --output combined-replay.json
cmp combined-replay.json transpose-products-combined.json
python3 check_product_transposes.py --receipt combined-replay.json \
  --original-products ../square-additive/pair-products/pair-products-result.json
```

The independent checker uses rational arithmetic to verify all 20 known cells on each shape, affine-square inequivalence, the exact four columns hit by every recorded extra offset, and the transposed row and column sets. It reconstructs every admissible choice of five rows in a quartet from the published offsets and compares its complete set with the pooled-transition receipt.
