# Twenty-nine edges are necessary and sufficient

The least number of edges in a finite simple graph with clique number at most three and chromatic number at least five is **29**. The lower bound below combines a structural reduction with an exhaustive finite calculation. The computer proof exposes vertex permutations and colourings for the graph classification; two separate algorithms check the remaining neighbourhood constraints.

## Reduction to a nine-vertex cover

Suppose a four-clique-free graph with at most 28 edges needs five colours. Choose an induced vertex-minimal obstruction $G$. Every one-vertex deletion of $G$ has a four-colouring, so every vertex has degree at least four. The degree sum gives $|V(G)|\leq14$. At order 14 every degree equals four. The verified four-regular critical-graph argument rules out this case; its proof finds a four-cycle and extends a colouring over that cycle, allowing its possible chord. The complete statement appears in `CriticalSupportBound.lean`.

At order at most nine, every vertex can be put in a nine-vertex cover. At orders 10 to 12, delete a vertex and four-colour the remaining graph. There are at least nine remaining vertices, so one colour class contains at least three. This independent class has a complement of size at most nine.

At order thirteen choose a vertex $v$ of degree four, which exists since the average degree is at most $56/13$. Write $A=N(v)$ and let $B$ be its eight other nonneighbours. Suppose there is no independent four-set. For any $w\in B$, the nonneighbours of $w$ in $B\setminus\{w\}$ form a clique, because two nonadjacent such vertices would form an independent four-set with $v,w$. Thus $w$ has at least four neighbours inside $B$.

The four vertices of $A$ include a nonadjacent pair $x,y$. Their common nonneighbours in $B$ likewise form a clique of size at most three. At least five vertices of $B$ therefore have a fifth neighbour in $A$. Adding the minimum degrees of the other eight vertices gives a degree sum of at least $5\cdot5+8\cdot4=57$, a contradiction. The independent four-set has a nine-vertex complement. This argument is checked in `ThirteenIndependentFour.lean`; `NineCoverReduction.lean` composes the three order ranges.

## The finite problem

Index the cover by nine positions, using isolated placeholders if necessary. Write $H$ for its induced graph. All vertices outside $H$ are independent. Each outside vertex is described by a subset $S\subseteq V(H)$ of neighbours. The subset is triangle-free in $H$, since the outside vertex cannot complete a four-clique. The attachment costs exactly $|S|$ additional edges.

Consider all proper four-colourings of $H$ up to renaming the colours. A neighbourhood $S$ blocks precisely the colourings which use all four colours on $S$. A family of neighbourhoods forces five colours precisely if the union of its blocked colourings is the full set of proper colourings of $H$. We must exclude such a union at total cost at most $28-|E(H)|$. The graph-to-neighbourhood reduction with its exact cost is in `NineCoreAttachments.lean`.

## Coverage of all core graphs

Begin with the seven-vertex catalogue in `seven-colouring-family.json.gz`. Its own verifier starts with the empty graph and checks every possible extension through seven vertices. Representatives containing a four-clique can be discarded permanently.

For each remaining representative on $k=7$ or $8$ vertices, attach the next vertex with every one of the $2^k$ possible neighbourhoods. Every row of the second certificate contains one actual witness. A four-clique row identifies its four vertices. A three-colouring row gives a colour to every vertex and is used only at the final level. A representative row supplies a permutation; the verifier compares every edge under this permutation. A three-colourable core extends across every family by using an unused colour for all outside vertices. Induction shows that every still-relevant core occurs in the final list, with no reliance on an external graph census.

| Extension | Cases | Four-clique witnesses | Three-colouring witnesses | Permutations | Distinct retained representatives |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seven to eight vertices | 87,680 | 18,368 | 0 | 69,312 | 6,431 |
| Eight to nine vertices | 1,646,336 | 465,439 | 1,024,274 | 156,623 | 14,664 |

## Two checks of the edge budget

The first verifier generates the proper colourings of each core as restricted-growth strings, giving each new colour its first available index. For each triangle-free neighbourhood it records the proper colourings blocked and the number of incident edges. Neighbourhoods that block nothing can be discarded. An option can also be discarded when another option blocks a superset at no greater cost.

At a search state, choose a colouring still unblocked by the previously selected neighbourhoods. Any counterexample must include some remaining neighbourhood that blocks this particular colouring. Branch on every such option that fits the residual budget, updating the unblocked set and subtracting its cost. If an unblocked colouring has no affordable blocking option, the state is proved. The argument terminates because every effective option has at least four neighbours. Sharing identical pairs of residual budget and unblocked set only reuses previously established conclusions. The semantic rule, including cheaper dominating options, is stated in `CoverSearchSound.lean`.

The second verifier independently generates each core's proper colourings and every triangle-free neighbourhood in C++. It tests all unions of two groups of at most two effective neighbourhoods each. This suffices because the 14,664 retained cores have between 10 and 25 edges (the program also checks that the residual budget is below 20), while each effective neighbourhood costs at least four. Among groups blocking exactly the same set of colourings, it retains the least cost. For each first group leaving a colouring unblocked, it checks all affordable second groups that block that colouring. This exhaustive test found 1,467,725 distinct neighbourhood offers and compared 620,897,618 affordable pairs of groups. None covered every proper colouring. The empty group and singleton groups account for possible obstructions using fewer than four neighbourhoods.

## Attainment

Take the graph on $0,\ldots,6$ with edges
$02,04,06,12,13,15,23,24,35,36,45,46,56$.
Add four mutually nonadjacent vertices with neighbourhoods
$\{1,2,4,5\}$, $\{2,3,4,5\}$, $\{0,2,3,6\}$ and $\{2,3,4,6\}$, respectively. This gives $13+4\cdot4=29$ edges. Direct enumeration checks all 330 four-subsets for a four-clique and all proper four-colour partitions for a colouring. The graph has neither. A five-colouring in vertex order is $(0,0,1,2,2,1,3,3,0,4,0)$.

The bound concerns finite vertex colouring. The registered infinite edge-colouring problem Erdős 595 requires an additional argument.

## Reproducing the finite calculation

From the extracted packet directory, a Python 3 interpreter and a C++20 compiler suffice. The first command verifies the integrity of the supplied files. The third command reconstructs every graph represented by each table entry, checks its witness, runs the independent pairing calculation, and verifies the 29-edge example.

```sh
sha256sum -c SHA256SUMS
c++ -std=c++20 -O2 -pipe nine_cover_pairs.cpp -o nine_cover_pairs
python3 replay_nine_cover.py seven-colouring-family.json.gz tables ./nine_cover_pairs
```

The second algorithm can be rerun from the certified nine-vertex representatives. It recomputes the case reports by default. All 14,664 cases pass. The full search visits 4,608,748 distinct states, with at most 59,374 for one graph.

```sh
python3 check_nine_hard.py tables --workers 3
```

To regenerate the graph catalogue, start with a fresh output directory and run the two commands below. Each retained representative comes with explicit permutation witnesses, so the final verifier can check whichever representatives the generator produces.

```sh
python3 seven_catalogue.py regenerated-seven.json.gz --generate
python3 cover_catalogue_audit.py regenerated-seven.json.gz regenerated-tables --generate
```

The graph-theoretic reduction and the supplied catalogue play distinct roles in the proof. The Lean theorem `four_colour_of_positive_nine` proves the general lower bound from the precise predicate `PositiveNine`. The included calculations discharge that predicate by exhaustive enumeration in Python and C++. An independent Lean kernel replay of every numerical case remains open. The packet includes per-case search statistics, recorded replay output and source hashes.

Jensen and Royle established that the least possible order of a five-chromatic four-clique-free graph is eleven. Their order result provides context for the attaining example. The edge-count argument above checks its own classification. See T. Jensen and G. F. Royle, *Small graphs with chromatic number 5: A computer search*, Journal of Graph Theory 19 (1995), 107–116. [DOI](https://doi.org/10.1002/jgt.3190190111)
