# The complete dense five-cube catalogue

There are 39,747 cube-isomorphism classes of square-free \(Q_5\) graphs with 54 edges, 546 with 55 edges, and 11 with 56 edges. The following table counts labelled graphs. An empty square has no retained sides.

| Edges | Total | No empty squares | One empty | Two empty | Three empty | Four empty |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 54 | 150,437,760 | 128,795,840 | 20,145,920 | 1,472,960 | 21,120 | 1,920 |
| 55 | 1,908,352 | 1,769,472 | 138,880 | 0 | 0 | 0 |
| 56 | 10,160 | 10,160 | 0 | 0 | 0 | 0 |

In particular every 55-edge graph has at most one empty square. For each of the 80 possible designated squares there are \(138880/80=1736\) such graphs, in agreement with the independent \(Q_2\times Q_3\) enumeration in *q5_empty55_catalog.cpp*.

## Exhaustive construction

Choose a direction carrying the fewest edges in a candidate graph with \(s\in\{54,55,56\}\) edges. Write \(v\) for the number in this direction, \(A,B\) for its two four-dimensional facets, and \(a,b\) for their edge counts, with \(a\ge b\). Then \(v\le\lfloor s/5\rfloor\), \(a,b\le24\), \(a+b\ge44\), \(a\ge22\) and \(b\ge20\). The four-dimensional upper bound follows by counting square incidences. To enumerate the required \(Q_4\) facets, form all square-free \(Q_3\) masks and join two of them using every eight-bit set of crossing sites. The join is admissible precisely when no edge present in both facets has both its endpoints in that site set. Test this condition and the threshold of 20 edges directly.

Normalize \(A\) by the \(2^4 4!\) cube symmetries, leave all placements of \(B\), and take every independent set of \(A\cap B\) in the permitted size range for the crossing sites. Splitting the 16 sites by parity, any subset of the even sites is independent; its available odd sites are exactly the complement of its neighbor set. Enumerating their submasks therefore covers every possible crossing set. Check that its direction really has minimum edge count. The existing five-dimensional upper bound of 56 suffices because the catalogue requests those three exact sizes.

For each output graph, consider every choice of a minimum direction, either choice of its larger facet on a tie, and every four-cube isometry taking that facet to its least mask. Minimize the tuple of normalized bottom mask, top mask and rung mask. The marked direction is mapped to the last axis, the chosen facet to the bottom layer. Taking all normalizations in this definition makes the resulting tuple a complete cube-isomorphism invariant. The number of transformations giving that identical least tuple is the order of the stabilizer. One such transformation to the canonical graph identifies the set of others with its stabilizer by composition. The corresponding labelled multiplicity is \(3840/|\mathrm{Stab}|\). The orbit verifier independently applies literal permutations and translations of the cube vertices.

## Reproduction

Compile *q5_dense_orbits.cpp* with a C++20 compiler. Run the executable with argument 54 to output all three sizes. Each line contains edge count, a hexadecimal 80-bit mask, and labelled orbit size. Axis \(i\), numbered from zero, occupies bits \(16i,\dots,16i+15\); within it the index is the lower endpoint with bit \(i\) removed. Default C locale, LF line endings and the original output order give SHA-256 **26345db97a70e4b7dc99ed26a8ee852a5c83e5b7ebc4643275dc8a075d06dbb3**. The full text is reproducible from the source. Run *check_q5_dense_catalog.py* on the generated catalogue to check distinct orbits, stabilizer orders and all face occupancies.

```bash
g++ -O3 -std=c++20 -Wall -Wextra -pedantic q5_dense_orbits.cpp -o q5_dense_orbits
./q5_dense_orbits 54 > q5_dense_reps.txt
sha256sum q5_dense_reps.txt
python3 -B check_q5_dense_catalog.py q5_dense_reps.txt
```
