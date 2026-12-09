# Eight large lines on thirteen points

The standalone theorem `Erdos19.EightSearch.color_eight_full_support` handles an eight-line case inside the registered Erdős 19 reduction. It constructs a proper 13-coloring of every line in the original family. Its assumptions are the original pair-cover and linearity conditions, at least 55 total lines, minimum line size two, maximum size five, exactly eight lines of size at least three, all 13 points on the union of those eight lines, and absence of a proper five-coloring of those eight lines.

## Reduction to a six-clique

Give an edge to two of the eight lines when they are disjoint. A checked graph decision tree produces an explicit vertex permutation and one of five configurations. A three-edge matching gives three disjoint pairs of lines and two singleton color classes. A triangle and a disjoint edge give classes of sizes three, two, one, one and one. A four-clique gives one four-line class and four singletons. Each configuration supplies the excluded five-coloring.

If a two-vertex cover exists, its six remaining vertices index pairwise intersecting lines. The exceptional configuration is a five-cycle in the disjointness graph and three isolated vertices. In geometric order the five rim lines meet consecutively and have disjoint diagonals. Their union saves at least five repeated incidences. Each outside line meets all five rim lines in at least three distinct points, as an odd cycle cannot alternate between just two representatives. The three outside lines therefore save nine more incidences.

For a large line of size $k$ between three and five, $3k\leq {k\choose2}-1+7$. The pair-cover and linearity hypotheses account for all 78 unordered pairs. With at least 55 lines they give a total pair loss at most 23. Summing over eight large lines yields at most 26 incidences. The exceptional union consequently has at most 12 points, contradicting full support.

## Constructing and coloring all extensions

Normalize the first six pairwise intersecting lines by their incidence signatures. Their pairwise intersections give 352 exact set-partition covers. Adding private points under the actual point-count and pair-loss constraints leaves 907 viable marked bases. The seventh and eighth lines can each mark an existing point of a chosen incidence type or use a fresh point. Selecting the first indistinguishable point of an existing type preserves the full column multiset up to permutation. The admissible extensions on all thirteen points give 142,075 marked forms.

The original census assigns each form an explicit permutation and one of 239 models. Each model carries a concrete color table for the large lines and the remaining two-point lines. The table certifies that distinct lines of a common color are disjoint. A point permutation pulls the coloring back along the original line labels.

## Compact certificate

Each point has an eight-bit incidence column. To order the rows, a point of valence $d$ contributes $16^d$ to every row containing it. Sort the eight row sums, break ties by input index, permute the bits of all columns into that order, and sort the thirteen bytes. The entire 104-bit integer is the lookup key. Several keys can represent one model. Every lookup supplies a model index and a candidate row order. The original witness predicate checks all thirteen columns and the validity of the recovered permutation.

The independent replay reconstructed every one of the 142,075 marked forms from 1,475 distinct keys. The dictionary occupies 66,243 source bytes. The full standalone source occupies 359,479 bytes against the ordinary 524,288-byte limit. The theorem covers this eight-line subcase. The upstream leaf still includes its other requested cases.

## Verification

The full compact native run and the unpacked 65-module build were both queued on December 9. Their immutable inputs and job links are below. The independent JavaScript replay has passed. The Lean sources contain zero placeholders. A completed native verdict is required before publishing this subcase as verified.

- [Standalone Lean source at db7865291ba3](https://github.com/tharunekam/math-work/blob/db7865291ba3e8125967c38b658a335a31d1f4be/research/math-fleet/workers/w47/runs/erdos19-eight-line-clique/compact/EightFullSupportStandalone.lean)
- [Compact one-file kernel run](https://github.com/tharunekam/math-work/actions/runs/48231604716)
- [Unpacked full native run](https://github.com/tharunekam/math-work/actions/runs/48229689196)
- [Exact 142,075-form replay and original dictionary](https://github.com/tharunekam/math-work/tree/6d6c6a495af4cb34f38bd8544dc617ac0198fe4e/research/math-fleet/workers/w47/runs/erdos19-eight-line-clique)
