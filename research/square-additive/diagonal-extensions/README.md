# Extensions of the diagonal-seed search

The [independent reconstruction](../diagonal-seeds/README.md) recovered the eight rectangles reported by @sunidhiashtekar for $x<y\le1000$ and root denominators $q\le240$. The following runs extend the bound on the root denominator, the larger seed, or both. The four runs contributed fourteen further affine-square classes. Each gives an exact five-by-four rectangle. All twenty cells are checked in the original and normalized coordinates.

| Larger seed $y$ | Maximum $q$ | Seed pairs | Non-anchor labels | Exact edges | Five-by-four rectangles | New classes | Seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $1\le y\le1000$ | 480 | 127 | 3,369,240 | 617,878 | 11 | 3 | 22.385 |
| $1000<y\le2500$ | 480 | 187 | 8,046,254 | 960,009 | 5 | 5 | 71.601 |
| $1\le y\le1000$ | 900 | 127 | 6,761,033 | 1,156,554 | 12 | 1 | 70.627 |
| $2500<y\le5000$ | 360 | 319 | 12,602,722 | 1,202,692 | 5 | 5 | 108.547 |

The 1000/900 run includes the 1000/480 run, so their edge and label counts overlap. The two larger-seed bands are disjoint. The initial comparison set was the 454 [previously checked shapes](../../rational-fifth-row/combined-transpositions.md) and [21 distinct external five-label configurations](diagonal-prior-external.json). The identification requires a rational-square scale and an additive translation. A candidate is also compared with all earlier outputs in this series. Whenever two equivalent fixed-label configurations have different known full rows, their row sets are merged and tested for a five-by-five witness.

For each admissible coprime seed $x,y$, the graph contains all rational labels $t$ for which $t+2x^2$ and $t+2y^2$ are rational squares with reduced root denominator at most $q$. The two diagonal labels are removed from the vertex set and restored in the final rectangle. Vertex generation uses every positive factor pair of $2(y^2-x^2)d^2$ for $1\le d\le q$. Self-loops are permitted. All pairwise square tests use exact integer arithmetic. The engine tests for a common third neighbor for every three-row, two-column rectangle and would immediately emit both sets for a full witness. None occurred in these bounded graphs.

Unlike the smaller published range, a denominator can now be divisible by a sieve prime. Such a vertex passes that sieve unconditionally; the final integer test still decides its edges. For the seed $(1,7)$ at $q\le480$, direct verification with no modular sieve recovered exactly 3,594 vertices, 2,712 edges and no rectangle. For $(17,31)$ at $q\le480$, the separate verifier checked every pair of 7,610 labels, recovering 3,621 edges and both rectangles.

Each stage has an exact raw stream, normalized seed records for its new classes and a receipt listing all of its rectangles. All normalized entries include the original fixed rational labels and row offsets, the chosen anchor, and the square multiplier. The first two names below identify the maximum seed and maximum denominator.

| Stage | Raw graph counts and rectangles | New five-label seeds | Verified receipt |
| --- | --- | --- | --- |
| 1000/480 | [Raw stream](diagonal-1000-480.raw) | [Three records](novel-diagonal-1000-480.json) | [Receipt](diagonal-1000-480.json) |
| 2500/480 | [Raw stream](diagonal-2500-480.raw) | [Five records](novel-diagonal-2500-480.json) | [Receipt](diagonal-2500-480.json) |
| 1000/900 | [Raw stream](diagonal-1000-900.raw) | [One record](novel-diagonal-1000-900.json) | [Receipt](diagonal-1000-900.json) |
| 5000/360 | [Raw stream](diagonal-5000-360.raw) | [Five records](novel-diagonal-5000-360.json) | [Receipt](diagonal-5000-360.json) |

To reproduce a stage, compile and invoke the program from this directory. The two trailing zeros are the initial resume coordinates. A completed raw stream must agree byte-for-byte.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror extend_graph.cpp -o extend-graph
./extend-graph --band 0 1000 480 0 0 > replay-1000-480.raw
cmp replay-1000-480.raw diagonal-1000-480.raw
python3 ../../rational-fifth-row/diagonal_band.py --lower 0 --upper 1000 --q 480 \
 --raw replay-1000-480.raw --known diagonal-prior-external.json --elapsed 22.385 \
 --receipt replay-1000-480.json --new-seeds replay-seeds.json
cmp replay-1000-480.json diagonal-1000-480.json
cmp replay-seeds.json novel-diagonal-1000-480.json
```

For the second stage use bounds `1000 2500 480` and add `novel-diagonal-1000-480.json` after the prior external records in `--known`. For the third, use `0 1000 900` and append both previous new-seed files to `--known` in table order. The fourth stage uses bounds `2500 5000 360` and includes the three earlier new-seed files. The Python driver accepts `--engine ./extend-graph` to run the calculation, retaining completed seed records across an interruption. Wall-clock time depends on the machine.
