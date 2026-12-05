# Bipartite pair supports with unequal degrees

Keep the incidence notation and precoloring of `SubcubicPairs.md`. The pair graph can be arbitrarily dense in the following extension.

**Corollary.** If the pair graph is bipartite and the degrees at the ends of each pair differ by at most three, any proper coloring of the larger supports from the `n` colors extends to all supports.

Indeed, on a pair with endpoint degrees `p ≥ q` the incidence budget gives `2|L| ≥ p+q+2`. If `p ≤ q+3`, then `2|L| ≥ 2p−1`, so the integral list size is at least `p`. Apply Theorem 3 of Borodin, Kostochka and Woodall, *List Edge and List Total Colourings of Multigraphs*, J. Combin. Theory Ser. B 71 (1997), 184–204. It provides an edge coloring of a bipartite graph from any lists of size at least the larger endpoint degree. [Original paper](https://doi.org/10.1006/jctb.1997.1780)

The actual coloring can allow larger degree differences. Write `s(x) = n−1−d(x)−2b(x)` for unused incidence budget and `h(x,y)` for the number of colors used on some large support through each of `x` and `y`. Direct inclusion–exclusion gives

    2|L(xy)| = 2 + d(x) + d(y) + s(x) + s(y) + 2h(x,y).

Thus the exact condition for applying the same theorem edge by edge is

    |d(x)−d(y)| ≤ 2 + s(x) + s(y) + 2h(x,y).

For instance, an incident line of cardinality four uses one more unit of incidence than allowed for in the minimum size-three count, contributing at least one unit to the relevant surplus. The local criterion can therefore keep pairs whose endpoint degrees differ substantially if those endpoint incidences are sufficiently inefficient. This result uses the published bipartite list theorem. It gives no unrestricted conclusion for a nonbipartite pair component.
