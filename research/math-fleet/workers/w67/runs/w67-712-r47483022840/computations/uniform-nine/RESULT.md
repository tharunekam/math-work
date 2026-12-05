# Uniform eight- and nine-colour weighted templates

The exact density in the equal-weight eight-colour slice is **279/512**. With nine equally weighted colours the optimum is **405/729 = 5/9**. These bounds also apply to any finite template weighted by integer multiples of 1/8 or 1/9, respectively. Replace each colour by its indicated number of clones to recover the uniform case. The cyclic three-part templates of sizes (3,3,2) and (3,3,3) attain the two maxima.

As in the seven-colour calculation let A count accepted repeated-colour types and E count accepted triples of distinct colours. The ordered numerator is 3(A+2E). On eight colours any contender with A+2E ≥ 93 has E ≥ 33. One seven-deletion has at least ceil(5·33/8) = 21 ordinary edges. The independent seven-colour computation bounds its arcs by 17, so A ≤ 24. This gives E ≥ 35, and a densest deletion now has at least 22 ordinary edges. All 90 isomorphism classes of eligible seven-colour parents were used.

On nine colours, A+2E ≥ 135 implies E ≥ 50. A seven-colour subset has at least ceil(35·50/84) = 21 edges, so A ≤ 17 + 15 = 32. This gives E ≥ 52 and an eight-colour subset with at least 35 edges. Its arc cap of 22 gives A ≤ 30 and E ≥ 53. Finally some eight-deletion has at least 36 edges. The six eligible eight-colour parents give the complete nine-colour search.

| Colours | E | Ordinary isomorphism classes | Labelled ordinary families | Maximum A |
|---:|---:|---:|---:|---:|
| 8 | 35 | 343 | 8,525,040 | 22 |
| 8 | 36 | 6 | 40,880 | 21 |
| 9 | 53 | 26 | 1,950,480 | 27 |
| 9 | 54 | 2 | 15,680 | 27 |

Each first program enumerates the legal graph links, removes symmetry using the ordinary vertex incidence structure, and optimizes the outgoing neighbour sets. The second program checks each orbit size and solves the independent maximum-clique formulation on 56 or 72 directional vertices. For completeness, count pairs (ordinary family, eligible deleted vertex) in two ways. The independent eight-colour program enumerates a disjoint cover by missing link pairs. The independent nine-colour program directly enumerates missing-pair masks by their cardinality. Every ordinary family in the stated ranges has a marked vertex, so agreement of all incidence totals proves coverage.

The n-colour primary program reads the previous n−1 directory's three-column rows.tsv. The verifier reads the local four-column checked-rows.tsv. Compile both C++ sources with c++ -std=c++20 -O3. The primary and independent JSON receipts give exact commands, compiler and source digests, input and output hashes and search totals.
