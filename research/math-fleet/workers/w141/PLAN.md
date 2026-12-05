# Erdős 64, cycles of length eight at orders 13–20

The canonical step is `Erdos64.erdos_64.R4.H1.R1.H1.R1.H1`. Upstream commit `91fb9c2dc8174c34f345dc48e8310df4a6f527dc` has reduction blob `e0fd3636f31f6e496a5c537e711d8a9045e3bb6c`.

1. For orders 13 and 14, the twelve non-returning two-edge walks from a vertex have distinct endpoints by absence of a square. Its uncovered incident edges occur in an even number since its covered incident edges are paired by triangles. There is room for at most one uncovered edge. Every edge therefore belongs to a unique triangle, which would force three to divide the number of edges, twice the order.
2. For orders 15–20, fix one vertex and name its four neighbors first. Edges among its neighbors form a matching. The remaining distance-two neighbors in the four branches are disjoint. Name these next, then the unused vertices. This leaves three rooted templates at each order, indexed by the number of edges of the matching.
3. Enumerate extensions of each template maintaining degree at most four. A candidate edge may be skipped permanently if an existing simple path of length three or seven already connects its endpoints. A vertex with fewer than four possible neighbors rules out the extension. Branch on the choices needed to saturate a vertex. Each pruning test must be justified for every extension and the completeness proof must include the template relabeling. Record counts separately at every order and template.
4. Build the bridge to the exact Lean statement and verify the complete file in the pinned checker. The author's prior count of 16,061 graphs is a comparison and does not certify our exhaustive search.

## Complete finite certificates

The final search starts with one vertex and handles all orders simultaneously. At a named vertex, partition its four neighbors into known names and new vertices. Consecutive fresh names record the new vertices. The cardinality bound leaves at most twenty names. A name is ineligible if the vertex already has four other neighbors or a certified path of three or seven edges would close a forbidden cycle. The Lean coverage lemma shows that the actual neighborhood always occurs among the choices that survive these tests.

The complete tree in `cert/cover.json` contains 1,875 partial graphs and 6,521 prospective neighborhoods. Of these, 4,647 close forbidden cycles and 1,874 grow into child graphs. Every terminal graph has an empty choice set. An independent Python replay verifies all 16,881 submitted paths and every edge of the full tree. The standalone Lean source encodes those witnesses and asks the kernel to evaluate the closed root calculation.

The alternative in `quotient/proofs/` identifies isomorphic states by explicit vertex injections. It covers the same theorem in 57 rows. Each of its 364 successor embeddings goes to an earlier checked row, and 370 choices close forbidden cycles. Independent decoding starts from the final Lean numerals and checks the 425 exclusions, all successor choices and each relabeling. This file checks one row at a time.

Both sources match the exact upstream target under the pinned catalogue linter. The isolated Lean checker must return acceptance before either can be submitted. Immutable source digests and the separate checker runs are recorded in `STATE.json`.
