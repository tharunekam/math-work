# A 46-point obstruction in a noncyclic section

This is an explicit partial incidence structure for the 133-point geometry question MO 460505. Its 46 points meet 143 labelled block traces. Every point is on thirteen traces, every pair of points occurs on exactly one, and the largest trace has six points. It realizes the marked 25-point configuration and five exterior pencils of the [first noncyclic certificate](noncyclic-sections.md), together with sixteen further exterior points and their incidences on the blocks disjoint from the marked set.

**Pairwise disjoint traces cover at most 44 of the 46 points. Thirteen traces of size at most five attain 44.** Consequently this particular partial incidence structure cannot occur inside a Steiner 2-(66,6,1) design. The obstruction depends on the sixteen additional points. The construction leaves open whether the five initial pencils admit a different completion.

## Points and block labels

The section points are 0 through 12. The twelve punctured vertices of the first archived one-factorization are numbered 13 through 24 in ascending surviving-vertex order. Points 25 through 29 carry the five certificate traces. The other sixteen points are ordinary exterior points, each on two section trisecants. Every incidence appears explicitly in [the block table](partial46.json).

The first 91 block labels give the seven fibers at each section point in the archived table's slot order. The next 26 give the lines of the traded section in lexicographic order. The last 26 are disjoint from the 25 marked points. The construction initially chose disjoint exterior labels for the five points sharing the special block. Each further exterior point selected two disjoint section lines, seven single-section blocks and four outside blocks. Its thirteen labels cover all earlier points once. Labels with zero or one currently marked point are retained so the count of blocks through each point can be checked.

| Current trace size | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Number of labels | 1 | 1 | 9 | 18 | 57 | 45 | 12 |

## Sharp obstruction

In any extension, a new point would need to share exactly one block with every existing point. The old points already have thirteen incident block labels, which is their replication number in a Steiner 2-(66,6,1) design. Therefore the old traces of the blocks through a new point would have to partition all 46 points. In particular, allowing arbitrarily many labels and allowing traces already full can only enlarge the possibilities for such a partition.

The verifier tests an exact cover of the whole point set and of each of the 46 subsets obtained by omitting one point. For each residual subset it chooses an uncovered point and branches over the nonempty block traces containing that point which lie inside the subset. Choosing a trace removes all its points. These branches exhaust all partitions because a partition uses exactly one such trace at the chosen point. The empty trace cannot change any covered set. All 47 searches fail. Thus any disjoint family covers at most 44 points.

The labels 60, 141, 41, 102, 44, 28, 2, 101, 51, 67, 135, 139 and 136 witness equality. They are pairwise disjoint, each has room for an additional point, and together they omit precisely points 17 and 23. Label 136 is the empty trace. Even with exactly thirteen eligible labels, the best possible next point would miss two of its required pairs.

## Verification

The checker independently compares the first 25 points to the original section and factorization and the next five to their previously recorded masks. It enumerates all 1,035 existing pairs, checks every replication number and block capacity, checks the trisecant counts, and runs the disjoint-cover searches.

```sh
python3 -I check_partial46.py thirteen.json partial46.json traded-witnesses.json.gz
```

The arguments use the [original factorization table](https://github.com/tharunekam/math-work/blob/909f417a7e53043f76c8f08f9c14f1544fb448f1/research/math-fleet/workers/w247/mo460505/disjoint-plane-walks/split-arc-construction/prime-factorizations/thirteen.json) and the [independently replayed five-pencil certificates](https://github.com/tharunekam/math-work/blob/abe607620d1c172781ce46f5d64b82ed627c4d6a/cleanup/mo460505-twelve-point-section/traded-witnesses.json.gz).
