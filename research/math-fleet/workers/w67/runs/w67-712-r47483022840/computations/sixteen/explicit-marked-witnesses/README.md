# Labelled triple systems with independent sets in a vertex link

Four tetrahedron-free triple systems witness lower bounds for F(n,p), the maximum edge count at order n with one vertex having p independent destinations in its link.

| Order | Independent destinations | Edges |
|---:|---:|---:|
| 12 | 7 | 130 |
| 13 | 7 | 171 |
| 14 | 7 | 217 |
| 13 | 8 | 168 |

Each example is given as a symmetric ternary relation on numbered vertices. The raw ordinary source is the triple-incidence word in lexicographic order. Remove exactly the triples containing the specified centre and two destinations. The recorded source index refers to its original ordinary roster. The source words in the packet make this check independent of roster ordering. The larger fifteen-vertex example with 272 edges and seven destinations is already recorded in the marked sharpness packet.

Run `python verify.py` and compare its output with `receipt.json`. The Lean helper asserts the exact edge count, symmetry, distinct endpoints, absence of tetrahedra, cardinality of the marked set and marked link independence. The checker request is for this finite helper.
