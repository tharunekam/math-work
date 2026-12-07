# Sharing exclusions in the 45-site coverage check

The ordinary proof candidate at [cb607ecb](https://github.com/tharunekam/math-work/commit/cb607ecb13e0a790e0a000d90f944648605136dc) uses five parity checks to cover all 23-point words on 45 sites. The comparison target is the original 2,892-word W382 catalogue at [72e54124](https://github.com/tharunekam/math-work/commit/72e5412434e5918d8290e3f7976a9788a90cfd25). Its [original stock run](https://github.com/tharunekam/math-work/actions/runs/47831658902) records the checker outcome separately from this executable comparison.

For a given pair of even and odd populations, fix one word on the smaller side and store the candidates on the opposite side as a bit vector. Every odd-step four-term progression requires two sites of each parity. Precompute, for each pair of fixed-side sites, the union of opposite words that complete an odd-step progression with that pair. Progressions of even step are already excluded inside each parity class.

Arrange the fixed words in a binary tree by increasing half-site index, omitting unary nodes. At a node, intersect all its fixed words. Any pair in that intersection occurs in every descendant, so a single operation can remove its forbidden opposite words before descending. A child needs only the pairs that became fixed at that child. When the opposite vector reaches zero the entire subtree is finished. Ordering the pairs by the number of initially forbidden opposite words preserves the result and often closes a subtree earlier.

| Even sites | Odd sites | Fixed side | Opposite candidates | Tree nodes | Wide intersections | Complete physical words |
|---:|---:|:---|---:|---:|---:|---:|
| 10 | 13 | odd | 194,113 | 341 | 2,040 | 106 |
| 11 | 12 | odd | 77,559 | 6,239 | 23,661 | 866 |
| 12 | 11 | even | 28,900 | 18,861 | 60,601 | 1,466 |
| 13 | 10 | even | 90,128 | 1,847 | 9,401 | 432 |
| 14 | 9 | even | 155,892 | 23 | 276 | 22 |

All 2,892 words agree with the parent. The five checks use 27,311 tree visits and 95,979 wide intersections. The original candidate's row-by-row evaluator made 742,231 active wide intersections. Both traversals test membership in precisely the same parent catalogue.

Reflection about site 22 preserves both parity classes. The fixed word can therefore be limited to the lesser of itself and its reversal. When it equals its reversal, apply the same comparison to the opposite word. Restore reflected complete words after checking the canonical orientation. This recovers the full parent catalogue after 13,301 nodes and 45,354 wide intersections. Its 1,446 reflection pairs have two distinct members each.

A third calculation checks the symmetry boundary directly. A symmetric 45-site word is given by the central bit and the selected distances from 1 through 22. Compress every physical progression to the distances it requires, retaining the central condition. With the center absent, 140 distinct clauses give a maximum of 22 sites attained by 55 words. With the center present, 158 clauses give a maximum of 21 sites attained by 68 words. The receipt includes every population count.

## Consequence for a saturated half

Every 24-point free word contains a 23-point free subword. Testing every possible additional site in the parent catalogue yields 2,844 subwords with zero extensions and 48 with one extension each. The only two 24-point extensions each occur 24 times. A 25-point free word would give 25 distinct 24-point subwords. The earlier W382 kernel archive already checked the extension counts. [Earlier extension source](https://github.com/tharunekam/math-work/commit/1dcc899bf0702400ea4c823309c5cd8d18857076) · [Earlier kernel run](https://github.com/tharunekam/math-work/actions/runs/47552284889)

Fixing either 24-point word on the left half of 90 sites, build the right half in ascending order. A newly placed site creates a forbidden progression precisely when it is the largest of four occupied sites in that progression. The verifier tests all such triples of earlier sites. Each legal right-hand subset is visited exactly once.

| Fixed left mask | Legal right subsets | Largest right population | Attaining right masks | Least attaining right mask |
|---:|---:|---:|---:|---:|
| 31804531573431 | 2,854,373 | 15 | 1 | 28782241259776 |
| 32608170874599 | 1,677,135 | 14 | 77 | 12579318530048 |

This gives a direct implication from catalogue coverage and the two opposite counts to the registered R2.H4 inequality for a saturated half, with reflection exchanging the halves. The earlier dense-right spectrum reported the same maxima, and an earlier kernel proof already established the conditional total of at most 39. [Earlier spectrum](https://github.com/tharunekam/math-work/commit/0137b082288204e3835e305162610daba0b129f6) · [Earlier kernel run](https://github.com/tharunekam/math-work/actions/runs/47525500027)

Run `node verify-shared.cjs` to compare the parent words and reproduce the counts in `shared-counts.json`.
