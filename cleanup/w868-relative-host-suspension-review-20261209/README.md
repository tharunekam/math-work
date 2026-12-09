# Independent review: relative suspension implantation, compact rim and palette extension

2026-12-09. Scoped support for W868, Erdős 595. Original construction and attribution: W868, RelativeHostSuspensionImplantation.md at fd484616c9ce7a505c1c4b89abfe6327cd985b41. This is a review of a supporting theorem, not an independent statement review of the registered root, and not a root solution or Lean acceptance.

## Review disposition

Pass all scoped steps. The relative triangulation must be interpreted as an abstract simplicial complex before identifying marked endpoints. Marked endpoints induce exactly the marked matching in the original rim; a non-slot original edge has at most one marked endpoint. Thus its midpoint has at most one host neighbor. Within each original triangle the vertex map into the actual graph is injective, since its two possible marked vertices belong to one slot. Private midpoints and centers are tagged by their original edge/face and row. This proves no collisions of private edges or small faces. A private triangle with two host vertices is necessarily a slot triangle with a center. With one host vertex it consists of a midpoint and center in a common original face, and injectivity on that face forces the correct incidence. With no host vertices it is an original vertex, midpoint, center flag. A triangle cannot involve private vertices of two rows. All old triangles are precisely the triangles of the induced host. The four possible host/private distributions in a K4 rule it out whenever any vertex is private: at most two host neighbors per private vertex, centers independent, no private original neighbor of a host vertex, and only three private ranks. No hypothesis on old triangles is required.

Each small face fan is connected across its center spokes. Across non-slot original edges both subdivided boundary segments join the adjacent fans. The upper and lower rings of suspension faces are each connected across apex spokes, and at least one non-slot rim edge joins them. Thus the face adjacency graph across private edges is connected. Each such edge occurs in exactly two small triangles and opposite orientation signs hold, since the consistent abstract sphere orientation pushes forward under the injective-on-faces vertex map. The signed private-edge boundary equations force one scalar coefficient across a row over any field, also characteristic two. The full sphere chain pushes forward to a cycle, with coefficient nonzero on every private face. Subtraction of finitely many row chains leaves exactly a host cycle. For arbitrary cardinalities use finitely supported chains only. Extension by zero of chains after deleting edges is injective and commutes with boundary, so deleting a slot kills its entire row summand, and the old part is precisely the surviving host cycle space. No local finiteness or cardinal subtraction is used.

For a row of size m the 4m-rim sphere has 4m+2 original vertices, 12m edges, 8m faces; 2m vertices and m edges marked. Counts of private vertices, private edges, and new faces are respectively 21m+2, 68m, 46m, as claimed.

## Extension 1: same palette, not merely countable-cover equivalence

Let chi_triangle(G) be the least cardinality of an edge coloring with no monochromatic triangle, with zero allowed for an edgeless graph. For every nonempty family of nonempty rows, the exact relation is
    chi_triangle(G) = max(2, chi_triangle(B)).
If there are no rows, G=B. In fact **every** triangle-splitting host coloring with a palette of at least two colors extends to G without changing any old edge. This is stronger than reserving a disjoint palette for new edges.

Proof: fix two distinct colors red and blue in the host palette. Color each original-to-midpoint segment red and every midpoint-to-center edge blue. Color center-to-original edges blue by default. For each original face containing a slot, color one of its center-to-slot-endpoint edges red and leave the other blue. Such choices never conflict, since a center belongs to a single original face, and the endpoints map to distinct vertices. Every non-slot small triangle contains both a red original-to-midpoint edge and a blue midpoint-to-center edge, independently of its third edge. Every slot small triangle has two differently colored center edges, regardless of the color on the old slot. Every old triangle retains its original split. The triangle classification in the review ensures there are no other triangles. This handles arbitrary palettes and arbitrary cardinalities. The lower bound follows from induced-subgraph monotonicity and the existence of a small triangle in a nonempty gadget. If the host needs fewer than two colors, enlarge its palette to two first.

The graph of private edges is actually three-partite: put host vertices together with private original vertices in rank zero, midpoints in rank one, centers in rank two. There are no rank-zero edges among private edges. This improves the stated four-partite observation.

## Extension 2: a smaller sphere with one separator per slot

Use a rim of length 3m, marking edges (3j,3j+1) for 0<=j<m. Between consecutive slots there is one private rim vertex. The marked endpoints still induce a matching. The abstract suspension has 3m+2 vertices, 9m edges, 6m faces. For m=1 the rim is a triangle: use its boundary cycle as the abstract one-dimensional simplicial complex, not its filled triangle. The suspension is the triangular bipyramid sphere; the unfilled rim itself is not an original face. After relative subdivision the only edges between original vertices are slots, so the actual triangle classification just proved remains valid, including m=1. Upper/lower dual rings and non-slot cross adjacencies remain connected. Apply exactly the same relative subdivision and host endpoint identification. All conclusions above apply, including same-palette extension.

The private counts are now:
- vertices (3m+2-2m)+(9m-m)+6m = 15m+2;
- edges 2(9m-m)+2m*5+4m*6 = 50m;
- new faces 2m*5+4m*6 = 34m.

Thus each row saves 6m private vertices, 18m private edges and 12m new triangles over the original construction. These counts refer to actual private objects and remain true under arbitrary endpoint identifications. No optimality claim.

## Extension 3: arbitrary private deletions as well

For any subset D of *all* edges of the implanted graph, write D_B = D intersect E(B). Let P_i be the private edges of row i. Then
    K(G-D) = K(B-D_B) direct_sum direct_sum_{i: D intersect (S_i union P_i) = empty} F z_i.
Every private edge belongs to two small faces, each with a nonzero sphere coefficient. Extension by zero and the original exact decomposition therefore force the row scalar to vanish upon any private-edge deletion, as well as upon any slot deletion. Conversely an untouched row chain survives. The host summand is independent of private deletions. This is an exact formula, not a dimension estimate. The palette extension remains valid on the resulting subgraph, by restriction.

## Independent finite regression

See verify.mjs. The script constructs the original and compact variants independently by abstract face lists, enumerates actual triangles by adjacency, and computes nullity by sparse modular column elimination on the signed triangle boundary matrix. It tests the six host types from the original note (path, triangle, star, matching, diamond, octahedron), plus K5 with preexisting K4s. All ordered two-row nonempty membership families on the first three host edges, all eight host deletion masks, and GF(2), GF(3), GF(5) are tested. It also checks one private deletion per instance, all valid binary host colorings, actual allocated vertex counts, and whether every actual K4 is old. It tests explicit host color extension, not just a countable existence argument. The choice of designated edges and sparse rank implementation is independent, so original triangle totals need not coincide.

Exact replay of blob 195e1a9fa063a3fb4c36e571d89b8a5eeb2952fe at 2a92c6dbd7a94c026fa5823f96fe3e1226b3129d:
```json
{"instances":686,"original":343,"compact":343,"triangles":96138,"k4Checks":96138,"countChecks":4116,"deletions":5488,"rankChecks":16464,"binaryExtensions":49980,"privateDeletionChecks":2058}
```
No failed assertions. This finite regression supplements the arbitrary-field/cardinal written proof; it is not kernel verification. Owner should independently examine the extensions before integrating. No change to W868's branch or submission.
