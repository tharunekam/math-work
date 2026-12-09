# Joint vertex-chromatic and edge-centred robust core

Written ZFC supporting theorem, 2026-12-09 UTC. This combines vertex-link chromatic peeling with the edge-centred robust tests in EdgeCentredSimultaneousBipartiteCore.md. It is not a solution of Erdős 595, and has not been Lean checked or independently reviewed.

## Theorem

For an arbitrary simple graph G, fix any countable family J of tests (t,r,s) from EdgeCentredSimultaneousBipartiteCore.md (including the finite or uncountable bipartite target options there). There is a greatest edge subgraph C of G satisfying both:

1. Every vertex incident to an edge of C has a link of uncountable vertex chromatic number in C.
2. For every edge of C and every j in J there are infinitely many distinct good pages in C for that test, with the same protected edge and finite blocker conventions as in the earlier note.

Moreover E(G) minus E(C) is countably triangle-free-coverable. Thus C is countably coverable exactly when G is. In particular every countable edge colouring of an Erdős 595 witness has a monochromatic noncoverable joint core, satisfying both restrictions simultaneously, with no cardinality restriction.

## Proof

Fix a well-order of the set of possible operations. Work on decreasing edge sets, keeping the ambient vertex set fixed. At each successor stage perform one available operation:
- Vertex operation: if a nonisolated vertex x has countably colourable link in the current graph, remove all current edges incident to x. Record a proper countable colouring q_x of that link and assign those removed edges the vertex-operation tag, their owner x, and the stage.
- Edge operation: if an edge e has only finitely many good pages for some j in J in the current graph, remove e. Record its chosen failing test j and stage. Record also the finite set of good pages at that stage (or choose it later from the fixed stage graph).

At limits take intersections. Each strict successor removes an edge; hence the process stops before |E(G)|^+ (for an empty graph stop immediately). Each condition is monotone under edge enlargement when considering only vertices/edges present in the smaller graph. Therefore no edge of any subgraph satisfying both conditions can be removed: at a vertex operation, if any edge of such a subgraph were incident to x, the link in that subgraph would be a subgraph of the countably colourable current link; at an edge operation its good pages would survive in the larger current graph. This proves by induction that the stationary subgraph is the greatest one, independently of the choice of operations.

Partition the discarded edges into a single class V_* of vertex-operation edges and the countably many classes R_j of edge-operation edges, grouped by chosen test. We show each class is countably triangle-free-coverable separately.

On V_* colour each edge xy removed by owner x with q_x(y). The endpoint y lies in the recorded link vertex set since xy is present at the removal stage. Suppose all three edges of a triangle belong to V_*. Pick its earliest removed edge, with owner x; necessarily x is a vertex of the triangle. All triangle edges are present at that stage, since none has yet been removed. Both spokes at x are removed in this very operation and have the same owner x. The opposite edge is present at this stage, so its endpoints are adjacent in the recorded link. Thus the two spokes have different q_x colours. This proves the colouring is safe on V_*. It does not require the triangle to survive to any limit stage, or any palette product across ordinals.

For each R_j use the edge-centred splitting proof of EdgeCentredSimultaneousBipartiteCore.md verbatim, with stages now taken in the mixed process: in a triangle of R_j choose the opposite edge e of least removal stage and centre x. Its three edges survive in the graph at that stage. Tag the face by e if x was one of the finitely many good pages; otherwise tag it by x with the corresponding finite blockers at that stage. The reverse centre-tag graph excludes the same K_{N,aleph1} as in that proof, because in any putative thinned support the minimum removal stage of its selected opposite edges is a stage at which every selected opposite edge and both of each face's spokes survive. The presence of intervening vertex operations makes no difference: the assertion is solely about actual removal stages of the selected edges. The endpoint-conflict lemma gives the countable splitter of R_j.

The discarded edge sets have disjoint countable labels. Use disjoint countable palettes for V_* and the R_j, so a monochromatic triangle could occur only in one class, already ruled out. This covers all discarded edges. Adding a cover of C if it exists proves one direction of the equivalence; restriction proves the other. For an arbitrary countable edge colouring of a noncoverable graph, at least one colour class is itself noncoverable, and the preceding theorem applies within that class.

## Additional scope and checks

The two separate stationary requirements do not justify alternating their respective fixed points merely through omega stages: uncountable supports and uncountable chromatic number need not be preserved under decreasing intersections. Nor is it valid to simply concatenate a fresh palette at each ordinal stage. The mixed argument above uses only countably many edge classes and reuses the owner-link colours globally. In particular it proves actual joint stationarity after the full transfinite process.

The vertex-operation condition really adds information: the complete tripartite graph on three sets of cardinality aleph1 satisfies every finite-blocker edge-centred bipartite test (every opposite edge is in a complete bipartite link, and the pages form the third part); it is K4-free. Every link is bipartite, so its joint core is empty. Its triangle-free cover by the three cross-part edge classes is explicit.

One can first delete any given countable family of countably coverable edge sets and apply the same theorem to the common residual, since their union is itself countably coverable. This yields simultaneous robustness in all of those residuals, by monotonicity, for the resulting subgraph. This observation does not supply robustness under arbitrary uncountably many deletions chosen after the core is constructed.

Status: written proof only; independent review and canonical formalisation outstanding. This is a necessary condition and coverability equivalence, not a construction of a K4-free noncoverable graph. The infinite existence problem is open.
