# Field ranks of lower-dimensional simplex incidences

For any collection of triangles or tetrahedra and any subset of their ridge coordinates, the rank of the restricted signed boundary over any field is at least half its rational rank. For genuine full ridge coordinates of a nonempty rationally independent tetrahedron family the inequality is strict. Consequently no two actual factors of dimensions at most three can meet the strict normalized-rank obstruction in SIMPLICIAL-TRANSFER.md, regardless of their vertex counts.

In fact put d for the dimension and retain r rationally independent columns. Only row-column incidence, and unit nonzero entries, are needed in the following pivot arguments. Whenever a nonzero remaining row has degree one or two, reserve it and remove all incident remaining columns. Such a step removes at most two columns and improves the field-rank lower bound by one: the reserved row vanishes on all later columns and is nonzero on a removed one. Repeat until all nonempty remaining rows have degree at least three. Let f denote the remaining number of columns.

Choose a uniformly random ordering of the m vertices. For each remaining simplex delete its smallest vertex. When the resulting ridge is a retained row, assign that simplex to the ridge. The distinct assigned rows support a triangular minor over every field: choose one assigned column at each such row and order the ridge rows by the lexicographic order on their vertex sets. Every other ridge in such a chosen simplex contains its smallest vertex and lies strictly earlier in that order. Diagonal entries are units.

For a retained ridge incident to t current facets, the assignment reaches it exactly when the smallest vertex of its union with its t possible extensions belongs to those extensions, of probability $t/(d+t)$. Thus on the core the rank over every field is at least
$$\sum_R\frac{t_R}{d+t_R},$$
summing over all nonempty retained rows. If d is two or three every summand is at least one half. The core still has f rationally independent columns, hence has at least f nonempty rows. Adding the reserved pivots proves the first assertion. With full coordinates the number of nonempty rows in a nonempty core is strictly greater than f, since the columns are cycles for the next boundary on its ridge rows and that next boundary is nonzero. If the core is empty, the last one or two columns are themselves linearly independent over every field: distinct full simplex boundaries have incomparable supports and the same nonzero cardinality, so they are nonparallel. Taking all these last columns gives strictness, also when the final step removes only one. The analogous strict statement holds for full triangle boundaries, and graph boundaries have field-independent rank.

## A vertex bound in higher degrees

For a genuine family with *all* ridge rows available let $D=m-d$ be the maximum degree of a ridge. A nonempty core has $D\ge3$. On the interval $3\le t\le D$ concavity gives
$$\frac t{d+t}\ge\frac{dt+3D}{(d+3)(d+D)}.$$
This can also be checked directly by multiplying by the positive denominators; it includes the endpoint case D=3. The sum of the degrees is $(d+1)f$. Write h for the number of distinct core ridges. As d-facet boundaries are independent cycles in the h-dimensional ridge space, $f\le h-\operatorname{rank}_{\mathbb Q}\partial_{d-1}$ on these ridge columns. For a fixed vertex, all the ridge columns containing it are independent, by inspecting the distinct faces that omit this vertex. Averaging their number over all m vertices bounds this rank below by $dh/m$. Hence $h\ge mf/(m-d)$. Substitution in the preceding sum gives the following core rank bound in every field:
$$
\operatorname{rank}_{\mathbb F}(\partial_d\mid\mathrm{core})\ \ge\
 f\frac{3+d(d+1)/m}{d+3}.
$$
It follows after restoring the peeled columns that the rank on the whole family is at least half its rational rank whenever d is at least four and $m\le 2d(d+1)/(d-3)$. In particular a four-dimensional factor on at most 40 vertices, a five-dimensional one on at most 30, and a six-dimensional one on at most 28 cannot have normalized top mod-p Betti above one half. Two factors in these respective regimes cannot meet the density obstruction. An individual such factor can still pair with a factor outside all these bounds.

These are deterministic geometric bounds for simplex boundary matrices. The argument does not establish this comparison in every dimension and vertex count.
