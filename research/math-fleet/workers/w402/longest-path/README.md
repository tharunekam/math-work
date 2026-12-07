# Longest paths in the two-defect graph

Choose a longest simple path in a finite graph. Every neighbor of either endpoint lies on that path, since an outside neighbor would extend it. A chord from the endpoint to a pivot on the path allows the suffix after the pivot to be reversed. This gives another longest path on the same vertices and can expose a different endpoint.

The enumerator starts with the positive edges of an ordered path. For each exposed endpoint of known degree one, it branches over every additional possible neighbor on the path. For exposed degree two, either the two known edges saturate a genuine exceptional vertex, or there is a third neighbor. At most two vertices may take the exceptional branch. Adding an edge to the endpoint of a known simple path of 3, 7 or 15 edges would create a forbidden cycle and is excluded.

The second search uses the conditions of the edge-minimal counterexample in the existing W402 reduction. Two high-degree vertices cannot be adjacent, the two marks are nonadjacent, and a neighbor of a mark has degree at most three. Consequently a vertex declared to have degree two cannot acquire a later positive edge. The first search does not require these additional conditions.

The first search exhausts path orders 3 through 14. The edge-minimal search exhausts orders 3 through 16. An unresolved positive diagram is recorded at orders 15 and 17 respectively. Only the endpoints reachable under the implemented rotations must have their full quota in such a diagram. Other vertices can still require neighbors, including neighbors outside the chosen path.

Run `node explore.mjs result.json --audit` for both numerical searches. The second implementation rechecks each candidate path as an actual permutation using actual graph edges and tests each excluded cycle by a reverse fixed-target search. The four- through sixteen-cycle exclusions and every endpoint witness were replayed in this way on all 83,397 closed-case search states. The Lean module contains the five generic existence, maximality, extension and rotation assertions. The finite search is currently a numerical result.
