# Every nine-point case with a top symmetry having a cycle of length at least five

Let X be an actual nine-vertex input of dimension four, whose family of five-vertex top faces is invariant under a permutation that has a cycle of length five or more. Then X admits a same-vertex integral-acyclic extension. The same holds whenever its top-family automorphism group has an element of order at least seven. Shorter top symmetries of the two order-twelve cycle types were also handled directly.

The exterior counts f≤30 and f≥40 are known without symmetry. We exhaust f=31,…,39. A nine-cycle is covered by TRANSITIVE-FOUR.md. An eight-cycle or seven-cycle permits at most one or two other points; a seven-cycle times a transposition has a power which generates the isolated seven-cycle. Likewise, taking a suitable power of any five-cycle and a disjoint permutation of the other four yields a generator of the isolated five-cycle. For a six-cycle there are three conjugacy classes on nine vertices, given by the remaining partition 3, 2+1, or 1+1+1. A permutation of order ≥7 with no cycle longer than four must have order twelve and both a four- and a three-cycle. Its two remaining points are fixed or transposed. This is the complete list of cases.

The sources four_large_cycles.cpp and four_cycle_units.cpp at 0a69b5027551c69ba96dcbf72464abbdd35e61bc give an exhaustive deterministic test. For each permutation compute its orbits of all 126 five-sets. Enumerate every orbit union with the specified size. Eliminate binary-dependent top boundaries and nonzero third binary homology of the top closure, both impossible in an integral-acyclic original. For each remaining F and apex a, remove the opposite physical rows of old caps from the off-apex boundary and select independent rows modulo two. Each successful square matrix has absolute determinant one, as certified modulo 1000000007: every column is a signed simplex boundary with squared norm at most five, h≤24 is enforced, and 5^12 is less than half this prime. Adding the signed-identity cap block gives a full apex certificate. If the search finds no such witness, the program tests dependence of the whole old boundary modulo 3,5,7,11,13. A modular dependence contradicts integral acyclicity by the universal coefficient theorem and the top-dimensional chain condition. Every candidate receives a definitive disposition.

| Acting permutation | Binary-admissible families | Physical units | Deficient at another prime |
| --- | ---: | ---: | ---: |
| 5,1,1,1,1 | 61254 | 61254 | 0 |
| 6,1,1,1 | 46197 | 46197 | 0 |
| 6,2,1 | 17673 | 17667 | 6 |
| 6,3 | 2322 | 2322 | 0 |
| 7,1,1 | 1011 | 957 | 54 |
| 8,1 | 424 | 424 | 0 |
| 4,3,1,1 | 1387 | 1387 | 0 |
| 4,3,2 | 261 | 261 | 0 |

To reproduce the exact f-by-f counts, compile each program with a C++20 compiler and pipe in the indicated orbit list for each cycle token.

```sh
g++ -std=c++20 -O3 four_large_cycles.cpp -o families
g++ -std=c++20 -O3 four_cycle_units.cpp -o units
set -o pipefail
for action in 5 6111 621 63 7 8 4311 432; do
  ./families "$action" | ./units
done
```

The first program writes its disjoint binary counts to stderr. The second writes signed-minor and higher-prime counts to stderr, and writes only unresolved families to stdout. The latter was empty for all eight actions. The symmetry assumption concerns only the top family.