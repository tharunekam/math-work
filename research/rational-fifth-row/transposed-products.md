# Four-column product collisions on transposed grids

The four-column difference-of-squares search is applied to all 26 five-label grids in the [signed transposition closure](transposed-grids.md). Every set of four columns is tested. For each rational offset recovered from a quartet, the driver tests all five sums, checks each exact square, and tries to construct the full natural-number witness.

If five rational squares at fixed integer columns have root denominator $q$, put $Q=q$ for odd $q$ and $Q=q/2$ for even $q$. For $\omega(Q)\le4$, the projective sign differences of the ten pairs cannot all be distinct unless some individual signs coincide. A disjoint colliding pair of pairs gives a signed sum of two products of roots whose double is integral. If two single-column signs already coincide, the single-root search covers the five-cell row. These two arguments together give full coverage for $\omega(Q)\le4$. The quartet search uses arbitrary-precision integers to enumerate its factor pairs and checks every rational offset found by solving the resulting quadratic or its linear degeneration.

To explore further configurations, the driver groups extra rows by their four square columns. It pools them with the four known full rows, enumerates every choice of five rows in each resulting complete rectangle and transposes. Equivalent five-label shapes share one registry. Each previously unseen shape triggers both the signed quotient search and the product search. The receipt distinguishes single extra-row transitions from transitions using two or more extra rows on one quartet.

## First pass on the 26 grids

The five quartets per grid produced 130 quartets in total. The algorithm enumerated 37,970,628 divisors and 14,430,894 admissible factor pairs. Of these, 1,343 passed its two-square tests. All 104 previously known full rows were recovered. Among additional offsets, 49 met four columns and none met five. Of those 49, 48 were already present in the signed search and one was additional: on normalized grid 438 the row $-864418105196415/1669264$ meets columns $0,1,2,4$. Its transpose is original grid 245.

Pooling two extra rows at a time yielded 80 more transpositions. All 80 are equivalent to original five-column configurations. No further fresh shape arose in this pass. The [exact receipt](transpose-products-pooled.json) records every transition and the hash of the product solver. Its SHA-256 is `5cd2ea2e8fe83550788b8712fc2e8ecef633f72b948991260322b3b034e301a1`.

The shared [product solver](../square-additive/pair-products/pair_products.py) checks its controls before processing any grid. In its five-prime control, the five rational roots have reduced denominator 15015. Independent incremental CRT reconstruction gives numerators 225450226, 649296649, 832785526, 918569926 and 1256651551. At offset $-1578151574/225450225$ these yield exact squares at integer columns 225450234, 1869974359, 3076207770, 3742603098 and 7004531143. All ten projective pair signs differ. For the fifteen divisions of four of the roots into two pairs, both signed sums of doubled products are nonintegral. Their smallest denominator is 9. This directly exhibits the limit of this coverage argument when a fifth prime block is present.

From the directory containing this file, replay with

```sh
git show 9679f891cb8eeecab836e40d335ea650263610c1:research/square-additive/pair-products/pair_products.py > recorded_pair_products.py
g++ -O3 -std=c++17 -Wall -Wextra -Werror split_pairs.cpp -o split_pairs
python3 transpose_products.py --solver ./recorded_pair_products.py --engine ./split_pairs --output product-replay.json
cmp product-replay.json transpose-products-pooled.json
```

Passing `--original-products` with the original 71-table product receipt additionally seeds the registry with its four-column hits before the traversal.
