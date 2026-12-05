# Nine-vertex theorem with a cyclic symmetry

Let X be a three-dimensional integral-acyclic simplicial complex on nine vertices. Suppose a permutation that is a single seven-cycle preserves the family of tetrahedra in X. Then X embeds on the same vertices into an integral-acyclic three-complex containing every triangle. This conclusion permits arbitrary lower faces of X and imposes no symmetry requirement on the extension.

## Integral basis criterion

Let K be the full two-skeleton on the nine vertices and choose an apex a. Restricting an integral two-cycle to its coordinates on the 56 triangles avoiding a identifies the two-cycle lattice of K with ℤ⁵⁶. For every such triangle t the boundary of the tetrahedron a∪t gives a signed unit at t and vanishes on the other 55 coordinates. These boundaries prove surjectivity, and a two-cycle supported entirely on triangles through a vanishes: its boundary at each opposite edge singles out the corresponding coefficient. This argument works over every field as well. In one lower dimension the analogous projection identifies the one-cycle lattice of the complete graph with ℤ²⁸.

Write F for the compulsory tetrahedra. Given a square determinant ±1 on |F| physical rows of their projected boundary matrix, append the apex tetrahedra corresponding to the unused rows. The resulting 56 boundaries are an integral basis of the two-cycle lattice by expansion along the added coordinate columns. Thus the complex with those tetrahedra and the full two-skeleton has zero H₃ and H₂. Its reduced H₀ and H₁ vanish because every vertex, edge and triangle is present. It contains X. A tetrahedron already in F which contains the apex must have its unique coordinate among the selected rows, so the appended set introduces no repeated column.

## Obstructions for a proposed family

Integral acyclicity implies acyclicity over every prime field. This follows from the universal coefficient theorem for a free integral chain complex. Consequently the columns of F must be independent over every prime and there are at most 56 of them. Let T be the triangle faces of F. Every cycle supported on T would be a cycle in X, and every boundary in dimension two of X comes from its |F| tetrahedra. Therefore dim ker(∂₂ restricted to T) cannot exceed |F| over any prime. The rank of that triangle boundary is at most 28 since its image consists of one-cycles in the complete graph, giving |T|≤28+|F| as a cheaper necessary condition.

## Finite verification

Label the moving vertices 0 through 6 in cycle order and the fixed vertices 7 and 8. Each tetrahedron orbit has size seven, and the 126 tetrahedra form 18 orbits. All 262,144 unions are covered. Relabeling the cyclic coordinates by multiplication by one of the 6 nonzero residues modulo 7 and optionally swapping the fixed vertices reduces the list to 25,824 representatives. The verifier derives these permutations independently, checks that the orbits are disjoint and covers the entire set of masks.

| Certified outcome | Labeled families |
| --- | ---: |
| More than 56 tetrahedra | 155,382 |
| Dependent top boundary over F₂ | 70,238 |
| Too many compulsory triangles | 22,700 |
| Compulsory second homology over F₂ | 2,769 |
| Dependent top boundary over F₃ or F₄₃ | 1,254 |
| Triangular integral minor at apex 7 or 8 | 9,285 |
| Further integral unit minor | 516 |
| Total | 262,144 |

The primary enumeration deletes singleton rows to identify triangular minors. The separate verifier reconstructs the signed faces, checks the obstructions in the full boundary matrices, and proves every triangular minor by deleting singleton columns. It checks the additional 43 minor representatives using SymPy's exact integer determinant, and the remaining 106 representatives by column elimination over the specified prime field. A residual certificate supplies physical triangle row indices in lexicographic order among triangles omitting its apex.

Run with Python 3 and SymPy in this directory.

```sh
python3 enumerate.py > first-pass.json
python3 residual.py first-pass.json > replay-certificates.json
python3 verify.py residual-certificates.json
```

The verifier returned exit zero using Python 3 and SymPy 1.14.0. Its output was

```json
{"cone_7": 1380, "cone_8": 7905, "middle_homology_mod2": 2769, "top_dimension": 155382, "top_kernel": 1254, "top_kernel_mod2": 70238, "triangle_count": 22700, "unit": 516}
```

The proof of this restricted theorem combines ordinary integral homology with exact finite certificates. A Lean kernel certificate for this classification and the unrestricted catalog theorem remain open.
