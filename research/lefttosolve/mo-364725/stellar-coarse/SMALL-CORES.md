# Small physical tetrahedron families cannot show a stellar descent failure

**Finite theorem.** Let F be a family of at most 19 distinct tetrahedra on any finite vertex set. If their actual signed triangle boundaries are linearly independent modulo two, they admit an integral full-column minor of absolute determinant one, obtained by peeling singleton physical triangle rows. The conclusion also holds with no facet-count limit on a vertex set of cardinality at most seven.

This is a restriction on the original, unsplit simplex matrix. In particular it rules out all candidate failures of descent from stellar subdivision of a single tetrahedron within these ranges. It applies to the unrestricted physical row criterion for a preceding-dimensional spanning tree. A separately prescribed apex may omit one of its triangular pivot rows; the statement by itself does not assert a unit in every chart.

Repeatedly choose a triangle appearing in exactly one remaining tetrahedron, put its row and that column aside, and delete the column. A full sequence is a triangular signed unit minor. If peeling gets stuck nontrivially, the remaining family F' is binary-independent and nonempty and has no triangle of degree one. Call such a family closed. Take an inclusion-minimal closed subfamily of F'. Every vertex link in a closed family is a nonempty triangle complex whose occupied edges have degree at least two. It contains at least four triangles (each edge of any triangle requires a distinct other triangle). Summing vertex–facet incidences shows that a closed family of k tetrahedra has at most k vertices. Thus for k≤19 it suffices to consider 19 labels, with unused labels allowed.

## Rooted enumeration and coverage

Start with one tetrahedron labeled 0,1,2,3. At a partial family, select an occupied degree-one ridge and branch on the tetrahedron that first closes it. The fourth vertex may be an already introduced vertex or a single new vertex, assigned the next unused label. Among the as-yet-allowed candidate tetrahedra through this ridge, branch successively and forbid earlier branch choices for the remainder of those siblings' subtrees. Given any rooted inclusion-minimal closed extension, take its first available coface in this order; when all such old cofaces are absent, name one new neighbor by the next fresh label. This branch always exists. The fresh coface is ordered after all those using old labels, so it is never forbidden along a later sibling before its vertex is introduced. Each proper partial subtree of the chosen minimal solution has an open ridge and the procedure cannot stop before reaching a closed subfamily.

Prune a branch as soon as an added physical tetrahedron is binary-dependent on the preceding ones. Integral-acyclic inputs with H2=H3=0 satisfy the resulting necessary top-independence test, and the finite statement itself assumes that test directly. With r available tetrahedra, at most 4r open triangles can be covered. Each occupied vertex is eventually incident to at least four tetrahedra as above, and every occupied edge to at least three (its graph link has minimum degree two). Thus total deficits below these minima cannot exceed 4r and 6r respectively. These bounds do not omit a possible solution.

`closed-core.cpp` conducts the search using exact binary Gaussian elimination and reports zero terminal closed families for these completed runs.

| Vertex cap | Facet cap | Partial families | Binary dependencies pruned |
|---:|---:|---:|---:|
| 19 | 19 | 26,183,869 | 487,528 |
| 18 | 18 | 6,394,814 | 131,121 |
| 9 | 19 | 13,022,322 | 431,213 |

For seven vertices top binary rank is at most 20, the dimension of the binary two-cycle lattice of the complete two-skeleton. An independently coded labeled enumeration represents each tetrahedron on seven vertices by its complementary triple. A physical triangle then has degree equal to the number of selected triples in its complementary four-set. Enumerate every three-graph on the first six vertices satisfying the no-singleton four-set condition (50,334 possibilities), and every six-vertex link graph for the seventh vertex compatible with the same condition. There are 2,298,355 nonempty labeled closed tetrahedron families having at most twenty facets. Independent physical column elimination found binary dependence in every one. The method enumerates the actual labeled families, without any rooted symmetry compression. The sparse rooted search on seven vertices also closed. [Independent labeled enumerator](https://github.com/tharunekam/math-work/blob/aca5d88de5989593780866e0903de9923450111e/research/lefttosolve/mo-364725/stellar-coarse/seven-complement.cpp)

## Structural bound used for larger searches

A closed binary-independent family of globally minimal facet count has every vertex in at least six tetrahedra. A four-facet vertex link must be the boundary of a tetrahedron. To see this, each edge of any chosen link triangle requires one of the three other triangles; equality forces their three outside vertices to agree by the condition on the newly exposed edges. Replace the four tetrahedra at that vertex by their opposite tetrahedron. The latter was absent, since otherwise the five simplices would have a binary top cycle. Every surviving ridge stays closed and the new family is still binary-independent, since a binary cycle using the new tetrahedron could be converted to an old one by replacing it with the cone on its boundary. This contradicts minimality. A link of five faces needs at least five vertices, each of degree at least three in its simple graph. Hence it has at least eight edges, impossible with fifteen triangle-edge incidences and each occupied edge used at least twice. The number of vertices in a global minimum with k facets is therefore at most floor(2k/3). The optional compile-time degree threshold six is only used with this separate minimum-counterexample argument.

```sh
g++ -std=c++20 -O3 closed-core.cpp -o closed-core
./closed-core 19 19
g++ -std=c++20 -O3 seven-complement.cpp -o seven-complement
./seven-complement
```

The exact unbounded root remains open. This finite exclusion lowers the remaining search space independently of the repaired examples and sufficiently fine subdivision arguments.
