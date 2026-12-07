# At least three triple-bearing point orbits under an order-eleven automorphism

A nonidentity automorphism of order eleven of a Steiner 2-(66,6,1) design has at least three point orbits each meeting some block in three points.

The [invariant-spread obstruction](../../single-transversal/coordinates/no-invariant-spread.md) rules out all transversal block orbits. The [earlier two-orbit theorem](../two-triple-orbits.md) rules out five or six arc rows. It remains to test the four-arc case. Both the C++ canonical occupancy recursion and the separate JavaScript generator produce the identical ordered list of 463 matrices without transversals and with exactly four arc rows. The other two rows have one triple and two doubles. All 13 column sums are six, each row uses all five nonzero unoriented within-orbit differences once, and each pair of different rows has inner product eleven.

The translation search fixes an origin on each point orbit and an independent origin in each block orbit. It allows every normalized three-point difference shape, assignment of the remaining distances to doubles, and relative cell translation. For each pair of point rows the translated difference rectangles must partition all eleven residues. The [base solver](../physical.cpp) applies this while placing coordinates. The [pair-pruned solver](pair-pruned.cpp) also tests the larger difference rectangles before fixing any of the physical offsets for a new row. Two such rectangles cannot share a residue. Rectangles of size one can fill any unused residues. Every physical placement passes this preliminary test. The full offset and point-pair verification remains present.

The base solver exhausted 144 matrices and the pair-pruned solver the other 319. Across 1,882,438,004 recursive coordinate visits, none of the 463 could place a fifth point row. Every matrix is included once in the [per-case data](physical.csv), with its two starting rows, solver, visit count and nonzero depth counts. The [summary](summary.json) binds the matrix list and the per-case record. This eliminates exactly the four-arc case. Actions with three or fewer arc rows still require analysis.

From this directory the following commands recreate and verify the complete calculation. The published [33-point Bose control](../bose-33-receipt.json) gives a genuine positive physical design for either solver.

```sh
c++ -O3 -std=c++20 ../matrices.cpp -o /tmp/c11-matrices
/tmp/c11-matrices 0 4 /tmp/c11-four-matrices.txt
c++ -O3 -std=c++20 ../physical.cpp -o /tmp/c11-base
c++ -O3 -std=c++20 pair-pruned.cpp -o /tmp/c11-pruned
for method in base pruned; do
  python3 replay.py /tmp/c11-four-matrices.txt "$method" > "/tmp/c11-four-$method.input"
  "/tmp/c11-$method" < "/tmp/c11-four-$method.input" > "/tmp/c11-four-$method.jsonl"
  python3 replay.py /tmp/c11-four-matrices.txt "$method" --result "/tmp/c11-four-$method.jsonl"
done
```
