# Fractional chromatic numbers of all induced subgraphs of the original Vega graph

For each of the 8,192 literal vertex masks, the table gives the fractional chromatic number of its induced graph. The full 13-vertex graph is the unique induced subgraph with value $35/12$. Every proper induced subgraph has value at most $32/11$.

| Fractional chromatic number | Original masks |
| --- | ---: |
| 0 (empty) | 1 |
| 1 | 176 |
| 2 | 4,654 |
| 5/2 | 2,828 |
| 8/3 | 423 |
| 11/4 | 53 |
| 14/5 | 38 |
| 17/6 | 10 |
| 29/10 | 4 |
| 32/11 | 4 |
| 35/12 | 1 |

An upper certificate consists of independent sets with nonnegative integer multiplicities and a common denominator $d$. Each vertex occurs with total multiplicity at least $d$. Dividing the sum of the multiplicities by $d$ gives a fractional coloring with the stated cost. A lower certificate assigns nonnegative integer weights to the vertices so that every independent set has weight at most $d$. Summing the covering inequalities of any fractional coloring against these vertex weights shows that its cost is at least the total vertex weight divided by $d$.

The exact verifier checks 228 lower and 243 upper certificates. It enumerates all 177 independent sets, including the empty set, on the original graph. Each lower certificate extends by zero to all supersets of its support. Restricting the independent color classes of an upper certificate covers every subset. For every nonempty mask, the largest certified lower value and smallest certified upper value agree. The verifier uses 40,356 independent-set inequalities and 2,256 covering inequalities. All certificate values use integer arithmetic.

## Homomorphisms into the Petersen graph

An original support has fractional chromatic number at most $5/2$ if and only if it admits a homomorphism to the Petersen graph. Realize the Petersen graph as the ten two-element subsets of five colors, with adjacency given by disjointness. Any such map gives a fractional coloring of cost $5/2$ by assigning weight $1/2$ to each of the five color classes. For the converse on this specific graph we have explicit maps. The five-cycle embeds into Petersen, and 13 additional maximal map records cover all 21 original supports that map to Petersen but not to $C_5$. The verifier checks disjointness on every supported original edge and tests all 8,192 masks in both directions. Exactly 7,659 masks map to Petersen.

All Petersen-mappable original supports are among the 8,072 supports already mapped into $F_3$. Of the 423 supports with fractional chromatic number $8/3$, 413 also map to $F_3$. The other ten have masks 2041, 2751, 5471, 6847, 7030, 7519, 7605, 7613, 7898 and 7899. They show that fractional chromatic number at most $8/3$ is insufficient for an $F_3$ map even among induced subgraphs of this single Vega graph. Each of the remaining 110 $F_3$ obstructions has fractional chromatic number greater than $8/3$.

This comparison identifies the limits of using Petersen homomorphisms to extend the $1/50$ equality classification. They add no positive support beyond the $F_3$ analysis, and no induced Petersen copy occurs in the original graph. The sparse-half deficit itself comes from the four-block and missing-edge inequalities, independently of the fractional-coloring certificates.
