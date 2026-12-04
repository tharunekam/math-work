# A nonregular global minimum-energy optimum also blocks every literal facet clone

The Q4 example in `facet-cloning-identities-and-obstruction.md` is regular
already. The following smaller example shows that nonregularity does not
guarantee an edge-preserving coordinate-cloning step.

Start with Q3, using bit coordinates 0,1,2 on vertices 0,...,7, and delete
exactly the three edges

```
(0,1), (2,6), (5,7).
```

They are disjoint, and every coordinate square contains exactly one of
them. The resulting graph G has nine edges and is square-free. There
are six coordinate squares, every edge lies in two, and any square-free
graph retains at most three edges in each. Therefore `2e<=18`, proving
that G is globally edge-optimal.

The six endpoints of the deleted edges have degree two. The remaining
vertices 3 and 4 have degree three. Thus `sum d=18` and `sum d^2=42`.
For every nonnegative integer degree d,

```
(d-2)(d-3) >= 0.
```

Summing over any graph with eight vertices and nine edges gives
`sum d^2 >= 5*18-6*8 = 42`. The example is consequently a global
minimum-energy graph at the global maximum edge count, while remaining
nonregular.

For each coordinate i, identify the two Q2 facets by deleting bit i
from their vertex labels. Their retained edge sets are as follows:

| Direction | Facet 0 edges | Facet 1 edges |
| --- | --- | --- |
| 0 | 01, 02, 23 | 01, 02, 13 |
| 1 | 02, 13, 23 | 01, 13, 23 |
| 2 | 02, 13, 23 | 01, 02, 23 |

Here `ab` denotes the edge with endpoint labels a,b in {0,1,2,3}.
Each facet is a three-edge path on four vertices, so its independence
number is two. In each splitting the two missing facet edges are adjacent,
and their intersection is a two-edge path together with an isolated
vertex. Its independence number is three. The actual graph retains
three vertical edges, hence

```
original: 3 + 3 + 3 = 9 edges;
either literal clone, with optimal vertical set: 2*3 + 2 = 8 edges.
```

Thus no coordinate and no choice of which facet to clone preserves the
edge maximum. In particular, an algorithm restricted to edge-preserving
literal facet clones cannot start regularizing this nonregular globally
normalized graph. This does not exclude independent relabeling of a
copy, another exact symmetrization, or an asymptotic construction allowing
a negligible density loss. It is not an asymptotic variance counterexample
and is not a Lean theorem.
