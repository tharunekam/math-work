# Four-cube empty-face families and boundary closure

The six coordinate faces of a three-cube contain each edge twice. In the class where every square has zero, one, or three retained edges, each three-cube therefore contains an even number of empty square faces. In dimension four the eight three-facets are the vertices of a dual graph, grouped into four opposite pairs. The 24 coordinate squares are exactly the edges joining vertices of different pairs. Thus the empty squares of any four-cube graph in this class form an even subgraph of this dual graph.

Three conditions suffice to force all selected squares to move in one common coordinate.

1. Every dual vertex has even selected degree.
2. Each of the 16 cube corners lies on at most two selected squares.
3. Whenever all four edges bounding a square already lie on selected squares, that square is selected.

For the selected family of actual empty squares, the third condition holds because every edge of a selected square is missing. It uses no information about the retained edges away from these boundaries.

Here is a finite proof of sufficiency. Choose a spanning tree of the dual graph. Each of the 17 remaining dual edges closes a unique cycle in this tree. These cycles form a basis over the field with two elements. They are independent because every basis cycle has its own edge outside the tree. Subtracting the corresponding cycles from any even subgraph leaves an even subgraph of a tree, which is empty by successively deleting leaves. The accompanying standard-library JavaScript program constructs this basis from the four-cube coordinates and runs through all \(2^{17}\) sums. Of the 254 that pass the corner test, 27 lack a common coordinate. All 27 violate boundary closure. The cube isometries split them into the following two classes.

| Representative | Isometry orbit | Selected squares | Further squares with covered boundary |
| --- | ---: | ---: | ---: |
| 33c30 | 3 | 8 | 16 |
| 3c330 | 24 | 8 | 6 |

The hex representation uses lexicographic order on the dual edges \((u,v)\). A facet label \(u\) fixes coordinate \(\lfloor u/2\rfloor\) to \(u\bmod2\), and \(u<v\) range over labels on distinct coordinates. Both classes can be inspected directly with this convention. A single enumeration therefore covers all orientations and placements of the selected squares. In a five-cube this result applies without changing the statement to each of its ten four-facets. Conditions 1–3 and the corner bound pass to every such restriction.

There are exactly 215 patterns satisfying all three conditions. To count actual labelled graphs with each pattern, fix every selected boundary edge to zero and require the parity of the four edge flags on each other square to be one. These linear equations over the field of two elements are exact: an unselected square then contains either one or three retained edges. Sixteen of the 215 patterns give inconsistent equations. The other 199 yield 35,216 labelled graphs, of which 2,448 have an empty square. Their empty-square histograms are 32,768 graphs with zero, 1,584 with four, 768 with five and 96 with six. The positive total agrees with the earlier independent direct enumeration of cube graphs.

Run `node four_cube_face_patterns.js` to reproduce every count and the isometry check. The finite classification and its complete replay are research evidence. The separate five-cube Lean proof needs a formal transfer of the parity, incidence and boundary conditions.
