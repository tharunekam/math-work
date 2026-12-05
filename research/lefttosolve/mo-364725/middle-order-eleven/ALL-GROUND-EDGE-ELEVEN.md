# Eleven edge rows against physical triangle columns

For every finite ground, all eleven-by-eleven minors of an oriented simplicial edge/triangle boundary have absolute determinant at most four. In particular the same bound holds on any prescribed eight-vertex ground. Transposition preserves all determinant magnitudes.

To reproduce, compile the checked source physical_edge_order.cpp with g++ -std=c++20 -O3 -DCHECK_ORDER=11 -o edge11. Then run node all_ground_edge_families.cjs 2 12 11 | ./edge11 with pipefail enabled. For a nine-vertex cap use 2 9 11. The sources are at 85076d630a2aa20a25513199bb5ef4c87aeddd96 (row classes) and 8b10d11cb751a668378adaafe2e836bd936d08e9 (signed determinant enumeration). The first streams connected families of distinct physical edges up to permutations of ground vertices. A connected graph with eleven edges uses at most twelve vertices. For each family the second enumerates combinations of eleven actual triangle cofaces, requiring each row and column to have at least two entries and some column to have at least three. Every signed matrix entry is the deletion-parity sign in the sorted triangle. Empty rows/columns give zero and unit rows/columns reduce the order. Disconnected support factors into orders strictly below eleven: a nonunit factor takes at least five rows, and a factor of magnitude three takes at least eight. The universal order-ten bound therefore limits those determinants to four. If all column degrees are two, decompose the signed graph incidence into connected square blocks. Each nonzero block determinant is one or two, so at most two nonunit blocks occur. These reductions also cover omitted cases when the row graph is disconnected.

All-ground generator and verifier stdout:
```text
order 2 accepted presentations 2 row types 1
order 3 accepted presentations 4 row types 3
order 4 accepted presentations 17 row types 5
order 5 accepted presentations 45 row types 12
order 6 accepted presentations 151 row types 30
order 7 accepted presentations 486 row types 79
order 8 accepted presentations 1658 row types 227
order 9 accepted presentations 5871 row types 710
order 10 accepted presentations 22167 row types 2322
order 11 accepted presentations 43079 row types 3672
families 3672 only_degree_two_candidates 1202
determinant_histogram 824594 139145 13034 1855 67 0 0 0 0 0 0
exceptions 0
```

At most nine vertices:
```text
families 2049 only_degree_two_candidates 292
determinant_histogram 609878 108755 13002 1855 67 0 0 0 0 0 0
exceptions 0
```

This finite result gives the integral column-lattice basis property for a physical restriction with at most eleven selected edge rows, using the independent rank-eleven joint mod-two/mod-three basis argument. More generally choose any independent row coordinates for a rational-rank-eleven restriction and compare its integral lattice there. If the maximal minors have gcd greater than one, a maximal minor attaining the gcd exists since the nonzero magnitudes belong to {1,2,3,4}. When the gcd is one, the column matroids modulo two and three have full rank. For a failed common basis an Edmonds cut U would satisfy r₂(U)+r₃(E−U)≤10. The modulo-two deficient side must be deficient relative to rational rank, or the complementary side's full mod-three global rank prevents the cut. Likewise for modulo three. Every physical rationally independent set of at most four columns stays independent mod two (all nonzero minors up to four are units); every such set of at most seven stays independent mod three. Each deficient side therefore has field rank at least four, respectively seven, a contradiction. A common basis has determinant prime to six, hence a unit by the four bound. Lower ranks follow from the universal order-ten result. Row-side assertions follow by transposing and using the same minor estimates for subfamilies.
