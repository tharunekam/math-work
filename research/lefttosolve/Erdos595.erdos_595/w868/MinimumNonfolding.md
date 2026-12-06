# The first realizable triangle system that cannot fold to one triangle has 29 labels

A system prescribes triples of labels that must be the three edges of a triangle in a simple, four-clique-free host. Distinct labels may map to the same edge. Every realizable system on at most 28 labels has a realization in a single triangle. There is a 29-label system with no such realization. The lower bound uses Olivier Lalonde’s published enumeration of edge-critical graphs. [Census and definition](https://users.cecs.anu.edu.au/~bdm/data/graphs.html#crit)

## Lower bound

Take any realization and discard host edges bearing no label. If the remaining support has a proper four-coloring of its vertices, regard the colors as elements of the plane over the two-element field. Color each labeled edge by the difference of its endpoint colors. This difference is nonzero, and on a triangle its three values are distinct. Sending the three nonzero values to the three edges of one triangle realizes all the requirements there. This argument also applies to coincident label images.

Suppose instead that the support fails to have a proper four-coloring. Take a subgraph minimal under deletion of vertices and edges with this property. The subgraph is connected, has minimum degree at least four, and is edge-5-critical. Indeed, deleting any edge gives a four-coloring, from which an extra vertex color on one endpoint gives a five-coloring of the original. With at most 28 edges it has at most 14 vertices. At order 14 the degree sum forces a connected 4-regular graph. Brooks’ theorem four-colors it, since the only 4-regular complete graph is the five-vertex clique. It remains to examine orders 5 through 13.

The published census has no edge-5-critical graph of order six. The table gives all other orders. The last column counts four-clique-free entries whose triangle edges have no rainbow three-coloring. The third column excludes a smaller support at every order.

| Vertices | Census entries | Four-clique-free with at most 28 edges | Four-clique-free with 29 edges | Nonfolding with 29 edges |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 1 | 0 | 0 | 0 |
| 7 | 1 | 0 | 0 | 0 |
| 8 | 2 | 0 | 0 | 0 |
| 9 | 21 | 0 | 0 | 0 |
| 10 | 162 | 0 | 0 | 0 |
| 11 | 4,008 | 0 | 14 | 10 |
| 12 | 147,753 | 0 | 0 | 0 |
| 13 | 8,311,809 | 0 | 0 | 0 |

## Upper bound

Take the graph on line 524 (one-based) of the eleven-vertex census, with graph6 code ``J?`DQnrNvx_``. Its 29 edges are the labels. Require the 22 triples given by its triangles. The graph itself is a four-clique-free realization. A fold would give each edge one of three nonzero vectors in the plane over the two-element field, with sum zero around every triangle.

A fold would induce a proper four-coloring of this particular host. Delete vertices successively in the order 0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10. At each deletion the remaining neighbors admit the following spanning path, in the same order of steps. The final vertex has no remaining neighbors.

| Removed vertex | Path through its remaining neighbors |
| ---: | --- |
| 0 | 4–6–8–10 |
| 1 | 5–7–8–10 |
| 2 | 6–8–10–9 |
| 4 | 6–9–10 |
| 5 | 7–9–10 |
| 6 | 8–7–9 |
| 7 | 8–3–9 |
| 3 | 8–10–9 |
| 8 | 10 |
| 9 | 10 |

Give the last vertex value zero in the binary plane, then restore the deleted vertices in reverse order. For a restored vertex $x$ with restored neighbor $y$, assign $p(x)=p(y)+c(xy)$, where $c$ is the putative fold. Two consecutive neighbors on the indicated path give the same value for $p(x)$ by the zero sum on their triangle with $x$. The path therefore makes this prescription independent of the neighbor. By induction every restored edge has its prescribed nonzero difference. The four vertex values form a proper coloring.

To rule out that coloring, first suppose vertices 8 and 9 receive different colors. Their adjacent common neighbors 6 and 7 use the two remaining colors. Vertex 10 sees 8 and 9. If it matches 6, vertex 3 sees all four colors on 8, 9, 10 and 7. If it matches 7, vertex 2 sees them on 8, 9, 10 and 6. Thus 8 and 9 must share a color $A$. The adjacent vertices 0 and 4 both avoid $A$ and see both 6 and 10. Since 6 and 10 avoid $A$, they must share a color to leave two colors available for 0 and 4. The adjacent vertices 1 and 5 likewise force 7 and 10 to share a color. This contradicts the edge between 6 and 7.

As independent checks, the verifier exhausts the three-colorings of the triangle-edge constraints and checks that the triangle boundary vectors span the 19-dimensional binary cycle space. [Explicit edges and triangle lists](critical-shadow-certificate.json)

## Reproduction

Download the graph6 files for column 5, orders 5 and 7 through 13, from the census into one directory, preserving file names. The file for order 13 remains gzipped. Run the following command with Python 3. The program streams every record, compares the uncompressed SHA-256 digests, and checks each histogram and the explicit witness. Its exhaustive claim uses the census’s completeness. [Verifier](critical_shadow.py) · [Census](https://users.cecs.anu.edu.au/~bdm/data/graphs.html#crit)

```sh
python critical_shadow.py --verify-census /path/to/census-files
```
