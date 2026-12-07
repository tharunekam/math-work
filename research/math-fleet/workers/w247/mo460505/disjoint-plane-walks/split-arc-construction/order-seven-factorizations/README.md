# Order seven on the fourteen-point factorization

The fourteen-point one-factorization inside a split 27-arc may have an automorphism of order seven even when the marked Steiner 13-section and exterior pencils break that symmetry. There are exactly four isomorphism classes of such one-factorizations. Each has one conjugacy class of order-three subgroups with two fixed vertices. Three classes contain non-Hamiltonian unions of factors and one is perfect.

| Representative | Paired starters | Full factorization automorphism group order | Admissible order-three subgroups | Hamiltonian factor pairs |
|---|---|---:|---:|---:|
| 0 | 0,0 | 42 | 7 | 15 |
| 1 | 0,1 | 42 | 7 | 36 |
| 2 | 0,2 | 21 | 7 | 36 |
| 3 | 2,2 | 84 | 7 | 78 |

## Completeness

An element of order seven fixes six or thirteen of the thirteen factors. Every invariant matching pairs the fixed vertices among themselves. A nonidentity permutation of order seven on fourteen vertices has either zero or seven fixed vertices, so it fixes none. Label its two vertex orbits by two copies of the residues modulo seven, with the generator adding one in both.

An invariant matching pairs every point in the first orbit to the second orbit with a constant difference. Indeed an edge internal to either seven-cycle has two translated copies meeting each of its vertices. There are only seven constant-difference matchings. Exactly six are used and a translation of one orbit relative to the other makes the missing difference zero.

The other seven factors form one orbit. Each contains one of the seven edges of difference zero. The factor containing the zero edge now has three further pairs inside each copy of the residues, on the six nonzero vertices. Translating these three pairs covers the complete graph on seven vertices exactly when their three unoriented differences are 1, 2, and 3. The three possible matchings on those six points are 13/26/45, 15/23/46, and 16/25/34, in the table's zero-based order. Thus there are nine ordered inputs in all.

The checker compares their literal edge tables as uncolored one-factorizations. A tentative vertex image determines the corresponding colors on all pairs of assigned vertices. An assigned vertex and assigned color force the image of its partner in that matching. When propagation stops, every possible unused image for the next vertex is tried. This enumerates the full isomorphism sets, including maps taking the initially distinguished order-seven subgroup elsewhere. The nine ordered inputs have four distinct isomorphism types. Their full automorphism groups give the subgroup counts in the table. Each of the seven subgroups in a row is conjugate to the one whose generator is printed.

Run `node classify.cjs > /tmp/order-seven.json` and compare the output with [the literal representatives and order-three actions](classes.json). This classification is on the fourteen-point factorization. The [split-arc construction](../README.md) requires additional exterior incidence data.
