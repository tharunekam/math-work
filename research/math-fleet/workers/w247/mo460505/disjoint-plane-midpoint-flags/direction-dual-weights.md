# Binary dual weights of six Steiner direction designs

For each of the six explicit \(2\!-\!(66,6,1)\) designs, let \(B\) be its 143-by-66 block/point incidence matrix over \(\mathbf F_2\). No kernel contains a word of weight fourteen. Such a word in any design would be a fourteen-direction hyperoval: the thirteen blocks at each marked point contain odd numbers of other marked points, whose sum is thirteen, hence one each.

| Design | Binary rank | Dual dimension | Least nonzero dual weight | Number at that weight |
| --- | ---: | ---: | ---: | ---: |
| Zagreb 1 | 64 | 2 | 26 | 1 |
| Zagreb 2 | 64 | 2 | 26 | 1 |
| Zagreb 3 | 64 | 2 | 26 | 1 |
| Banakh–Hetman–Ravsky, Example 3.1 | 53 | 13 | 16 | 15 |
| W247, tetrahedral group of order 12 | 51 | 15 | 16 | 15 |
| W247, Klein four-group | 52 | 14 | 16 | 15 |

The three Zagreb enumerators are \(1+x^{26}+x^{40}+x^{66}\). Each of the three other designs has five words of weight eighteen; their full distributions distinguish all three. The [exact weight lists](direction-dual-weights.json) include all 4, 4, 4, 8,192, 32,768 and 16,384 words respectively. Each list is symmetric about weight 33 since all blocks have even size.

The [reproducer](direction-dual-weights.cjs) reads the three explicit Zagreb tables archived with the [four published designs](../catalogue-extremal-projections/fourth-published-design/README.md), develops the eleven base blocks from [Banakh–Hetman–Ravsky, Example 3.1](https://arxiv.org/abs/2507.16009), and reads the [two W247 designs](../new-direction-designs/). For each table the program verifies all 2,145 unordered point pairs, row-reduces over \(\mathbf F_2\), checks every nullspace basis word against every original incidence row, enumerates each of its linear combinations and records its weight. The registered tables concern six particular designs. The unrestricted consequence is that any line-free fourteen-center failure of translation transitivity would require a direction design with a different dual weight profile at every point of its invariant even side; see the [fourteen-center reduction](fourteen-translations.md).
