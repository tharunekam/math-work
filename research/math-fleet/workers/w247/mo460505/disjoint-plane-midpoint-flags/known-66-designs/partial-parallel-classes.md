# Disjoint block sets and resolvability of six 66-point systems

Neither of the two W247 systems contains a parallel class. An eleven-block parallel class would cover all 66 points. The alternating-group example has exactly four nine-block partial parallel classes and no ten-block set. The Klein-four example has exactly twenty eight-block partial parallel classes and no nine-block set. The table gives the complete counts of unordered disjoint block sets in each of the six [independently compared designs](README.md).

| Design | Four blocks | Five | Six | Seven | Eight | Nine |
|---|---:|---:|---:|---:|---:|---:|
| Zagreb 1 | 201,773 | 242,476 | 87,997 | 7,735 | 0 | 0 |
| Zagreb 2 | 201,604 | 239,785 | 85,696 | 8,710 | 286 | 0 |
| Zagreb 3 | 202,449 | 246,012 | 93,080 | 9,958 | 234 | 0 |
| Banakh–Hetman–Ravsky | 200,400 | 233,556 | 78,324 | 6,500 | 140 | 0 |
| W247 alternating group | 200,752 | 235,424 | 79,448 | 6,288 | 108 | 4 |
| W247 Klein four | 200,180 | 231,924 | 77,008 | 5,696 | 20 | 0 |

All six have 143 one-block sets, 5,005 disjoint pairs and 55,055 disjoint triples. None contains a ten-block set. A complete depth-first search visits every partial class once by insisting on increasing block indices and intersecting the candidate list with the disjoint neighbors of each new block. An independent exact-cover search chooses the uncovered point with fewest available blocks and branches on every available block containing it. It returns zero full classes on both W247 inputs and all four published systems. Their full incidence tests precede these searches.

On the alternating-group table the four maximum sets form one orbit. Its representative has zero-based block indices `27,58,73,116,120,123,130,133,136`. Its twelve uncovered points form a 3-arc, with respectively 44, 51, 39 and 9 blocks meeting them in zero, one, two and three points. The five orbits of maximum Klein-four partial classes each have size four. One representative is `0,12,35,36,43,83,125,141`. The [complete orbit record](partial-parallel-classes.json) supplies representatives and hole intersection profiles for all five.

## A count valid for every 2-(66,6,1) design

Let $Q$ be the number of complete quadrilaterals and $D_4$ the number of four mutually disjoint blocks. Then

$$D_4=Q+148720.$$

A block meets 72 others. Two disjoint blocks have 36 common transversals, one through each cross pair of points, so exactly $143-2(73)+36=33$ blocks avoid both. This gives $143\cdot70/2=5005$ disjoint pairs and $5005\cdot33/3=55055$ disjoint triples.

For a disjoint triple there are $143-3(73)+3(36)-t=32-t$ blocks avoiding the triple, where $t$ counts its common transversals. Thus $4D_4=32\cdot55055-\sum t$. To count $\sum t$, fix a transversal $B$. Choose three distinct points of $B$, then choose a block other than $B$ on each selected point. For any two distinct selected points, a candidate meeting the first has five neighbors in the second pencil. Inclusion–exclusion leaves $12^3-3\cdot12^2\cdot5+3\cdot12\cdot5^2=468$ choices before subtracting the cases with all three pairwise meetings. When the three chosen blocks concur, their center is one of the 60 points outside $B$. Every other case gives a complete quadrilateral containing $B$. Hence the number of disjoint triples meeting $B$ is $\binom63(468-60)-Q_B=8160-Q_B$. Summing over $B$ counts every quadrilateral four times and gives the identity. All six independent enumerations satisfy it.

The existence of a resolvable 66-point system is a separate parameter question. Krčadinac's catalogue records it as open. The 2026 social-golfer survey gives an eleven-round construction and the pair-counting upper bound thirteen. These six full Steiner systems all lack a single parallel class. [Zagreb catalogue](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) · [2026 survey, Table 4](https://doi.org/10.3390/sym18020269)

Run `node check-partial-parallel.mjs` with the same network or optional input directory as [the primary comparator](check-six-designs.mjs).
