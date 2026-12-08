# Complete full-support 13-point Erdős 19 coloring census

Every full-support family in the registered H4 leaf has a proper coloring with thirteen colors. The finite computation covers all 19,748 isomorphism classes that pass its incidence, size and non-five-colorability hypotheses. Each row supplies an explicit coloring of all lines. The additional obstruction involving the subfamily M is never required.

## Scope and enumeration

Let L be a pair-covered linear family on thirteen points. Every line has at least two points, each pair belongs to exactly one line and no two lines share two points. The number of lines is at least 55. Between six and eleven of the lines have sizes from three to five, and their union uses all thirteen points. Their intersection graph cannot be colored with five colors. These are the geometric hypotheses of the registered full-support H4. The parent statement is frozen at Git blob `f3cac281fb9fcb974130eab69812ca32563ee094`.

For each possible number r of large lines, use two classes of vertices in a bipartite incidence graph. The thirteen point vertices have degrees from one to six. The lower bound encodes full support. For the upper bound, every large line through a point contains at least two other points, and different such lines have no other point in common. The r line vertices have degrees from three to five. The option `-Z1` enforces linearity. Coloring and isomorphism preserve the two vertex classes. Given these large lines, the original family is uniquely determined by inserting exactly the pairs they do not cover.

A large line of size s removes binom(s,2)−1 lines from the initial family of 78 ordinary pairs. Total loss is at most 23. The total incidence count lies between 3r and 3r+floor((23−2r)/3), as each extra incidence beyond the triple baseline costs at least three. The filter additionally checks the exact loss.

The independent verifier reconstructs each listed graph, verifies a six-clique or exhausts independent-set partitions to certify its failure of five-colorability, reconstructs every original line, and checks disjointness within every color. On each omitted, five-colorable geometry, the enumerator independently validates an explicit five-color assignment before omitting it from the certificate.

| Large lines | Generated | Within the loss budget | Require more than 5 colors | Contain a six-clique | Lines in completed positive certificates |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 3,843 | 3,843 | 1 | 1 | 66 |
| 7 | 42,876 | 30,083 | 13 | 13 | 736 |
| 8 | 174,802 | 174,802 | 239 | 239 | 13,411 |
| 9 | 395,149 | 395,149 | 590 | 590 | 33,843 |
| 10 | 3,054,380 | 3,054,380 | 9,452 | 9,403 | 522,404 |
| 11 | 2,375,832 | 2,375,832 | 9,453 | 9,362 | 529,368 |

## Coloring and verification

Each row in `all-colorings.tsv.gz` gives the masks of its large lines, a one-based index into `menu.txt`, and a color for each large line. For an uncovered pair {x,y}, add its two permuted vertex labels modulo thirteen. The 78 listed permutations suffice for every row. The decompressed archive uses ordinary integers and tabs and can be checked from Python's standard library.

```sh
python3 check-archive.py
bash reproduce.sh /tmp/erdos19-full-support-replay
```

The first command checks all 1,099,828 lines of the positive certificates. The second regenerates all geometries using nauty 2.8.9, verifies both colorability decisions, checks the positive witnesses using an independent C++ program and compares the regenerated archive byte-for-byte. It requires GNU C++ 20, nauty-genbg, Bash, sha256sum, gzip and Python 3. The `GENBG` environment variable may name the nauty executable. The canonical archive's SHA-256 is `ebb62e3f178d577240ed8acbda4c98ccce0da9d569ef0f74f4b07dec79bbd21f`.

The cyclic color construction and its general Lean soundness theorem come from the independently developed support-twelve subcase. The precise invariant of the table construction is in [CyclicColoring.lean](../support-twelve-census/cyclic/CyclicColoring.lean). Its C++ implementation and initial twenty permutations are from W9061632, commit `4439e869ef6aee65f9d4175a0de830399f73d4ce`. The no-five solver, the complete full-support enumeration and independent coloring replay are separate here. The global exhaustiveness argument uses nauty's unlabeled bipartite-graph enumeration. Formal Lean verification of that classification is a separate obligation.
