# Direct physical replay and exact multiplicities of the six higher Vega obstructions

The four minimal induced obstructions to an Andrásfai map and the two minimal induced obstructions to an ordinary three-colouring have the following numbers of vertex-subset copies in the full index-$i$ Vega graph. Copies here are physical subsets, with each subset counted once independently of automorphisms. [Universal obstruction theorem](https://github.com/tharunekam/math-work/commit/5e807ced8f8f60328f7a0ed422bec3f557dade6d)

| Physical model | Number of induced copies |
|---|---|
| Vega13 mask 2037 | $i(i-1)(i+1)(3i+20)/12$ |
| Vega13 mask 2041 | $i(i-1)(3i^3+8i^2+63i-2)/60$ |
| Eleven-site $ACBACBA$, exterior 85 | $i(i-4)(i-3)(i-2)(i-1)(i+1)(3i-1)/2520$ |
| Eleven-site $ACBACB$, exterior 117 | $i(i-3)(i-2)^2(i-1)(i+1)/120$ |
| Grötzsch graph | $i(i-1)(i+1)(3i+2)/12$ |
| Twelve-site $ACBAC$, exterior 127 | $i(i-3)(i-2)(i-1)(i+1)/20$ |

In particular the two eleven-site circular obstructions which do not occur at index three enter at **indices five and four** respectively. The new twelve-site ordinary obstruction first occurs at index four. Their physical mask representatives are 1,398,101 at index five and 241,061 and 261,413 at index four respectively, in the original core-block/exterior numbering.

For a particular exterior and a fixed core word $v_1\ldots v_k$, give the letters their phase numbers $0,1,2$. Successive chosen core column indices are weakly increasing, with a strict increment whenever $v_{j+1}\le v_j$. The final index is at most $i-2$ when the last letter is $C$, and at most $i-1$ otherwise. These constraints also exclude an earlier last-column $C$ followed by a later core vertex. If $r$ is the number of mandatory strict steps plus the terminal $C$ indicator, the number of placements is $\binom{i+k-1-r}{k}$ by subtracting the accumulated strict increments. A given physical subset has a unique exterior and ordered word. Conversely, every induced copy of a minimal forbidden graph must itself be one of the finite seed presentations: by the preceding theorem it contains one such presentation, and any proper induced subgraph is admissible for that test. Isomorphism distinguishes the models of the same size. Summing the binomials over the 39 and twelve seed presentations gives the six formulas. The checker expands each polynomial symbolically and records every binomial coefficient.

An independent C++ verification bypasses the core-word reduction and its recurrence. It constructs the physical adjacency from cyclic separations, reproduces the literal Vega13 and Vega16 input rows, and scans every 9-, 11- and 12-vertex subset at each of indices 2 through 6. A degree histogram removes impossible matches. The remaining 60,312 graphs undergo exact induced-isomorphism backtracking, comparing nonedges as well as edges. The program then takes the full upward closure of the physical masks and compares both complete support totals against the independent closed formulas.

| Index | Physical subsets tested for an isomorphism | Counts of the six models in table order |
|---:|---:|---|
| 2 | 806 | 13, 6, 0, 0, 4, 0 |
| 3 | 17,628 | 58, 34, 0, 0, 22, 0 |
| 4 | 218,348 | 160, 114, 0, 2, 70, 6 |
| 5 | 1,849,498 | 350, 296, 4, 18, 170, 36 |
| 6 | 11,700,675 | 665, 656, 34, 84, 350, 126 |

The independent check tests 13,786,955 induced subsets and accounts for all 38,346,752 physical support masks through index six. At index six the 33,554,432 masks partition into 30,181,256 admitting an Andrásfai map, 3,063,099 of circular value three, and 310,077 of circular value four. The all-index claim is supplied by the mathematical reduction and symbolic formula; this direct enumeration gives an especially large independent check at finite indices.
