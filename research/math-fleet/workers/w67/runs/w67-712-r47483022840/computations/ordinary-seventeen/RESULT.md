# Ordinary tetrahedron-free maxima on seventeen and eighteen vertices

The largest tetrahedron-free 3-uniform hypergraph on seventeen vertices has 405 triples. The upper bound uses the previously reconstructed complete roster of 958 ordinary sixteen-point extremizers. The three-class cyclic example with part sizes 6,6,5 has 405 triples and passes a direct check on all 2,380 four-sets.

Every sixteen-point restriction has at most 335 triples. Summing its seventeen single-deletion bounds gives 14E≤17·335, so E≤406. If E=406, a largest deletion has at least ceil(14·406/17)=335 triples. It must be one of the 958 supplied types. The deleted vertex has minimum degree and its link on the sixteen old points has exactly 71 edges.

For each parent H the search decides all link pairs. It excludes a link triangle exactly when its old three vertices form an edge of H, since such a triangle gives a tetrahedron with the new point. A vertex of old degree p needs at least 71−p link neighbours. Deleting two old vertices leaves fifteen points with at most 275 ordinary triples. If their old degrees are pᵢ,pⱼ and their old codegree is cᵢⱼ, their two link degrees minus their common pair indicator must be at least 406−275−pᵢ−pⱼ+cᵢⱼ. These bounds hold for every possible completion.

The C search finalizes each chosen point's entire remaining link neighbourhood. It uses the vertex bounds, the two-deletion inequalities, the total number of required edges, and disjoint forbidden triangles that require different pair omissions. It examines 22,173,769 search nodes across all 958 parents, with zero completed 71-edge links. All sixteen input points are represented by unsigned sixteen-bit masks. There is no orbit pruning in this invocation.

Run `python verify.py`. It authenticates the roster format, checks its 958 words for tetrahedra, reconstructs the lower example and compiles and executes the full upper-bound search. The sixteen-point coverage proof and the unconditional cap 335 are in the earlier ordinary335-classes and ordinary336-exclusion packets. The seventeen-point value is a finite extremal number and leaves the limiting density open.


On eighteen vertices, summing the eighteen one-vertex deletions gives 15E ≤ 18·405. The balanced cyclic construction with parts 6,6,6 attains 486. The verifier inspects all 3,060 four-sets of this construction.

For seventeen equally weighted colours let B=2E+A, where A counts ordered double-colour arcs. Ordinary triples survive fourteen one-colour deletions and arcs survive fifteen, so 14B+A ≤ 17·757 by the sixteen-colour score bound. As E≤405, we have B−810≤A, whence B≤911. The cyclic 6,6,5 template admits 96 arcs and has score 906. Its arcs connect each vertex to the entire following part. A seventeen-colour counterexample to density 5/9 would require B=910 or 911. These statements concern finite uniformly weighted templates.

The accompanying Lean source derives the extremal value at order eighteen from the order-seventeen bound and proves the cyclic lower bounds using the registered extremal numbers. The exhaustive seventeen-point upper bound has a native receipt.
