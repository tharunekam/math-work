# An independent set of five rules out a 28-edge critical host

**Proposition.** Let $G$ be a finite simple graph with at most 28 edges, minimum degree at least four, and no clique of order four. If $G$ has an independent set of size at least five, it has a proper four-coloring.

Choose five independent vertices and call their set $S$. The sum of their degrees counts each edge incident to $S$ exactly once, since no edge joins two of its vertices. At least 20 edges meet $S$. The induced graph on the remaining vertices has at most eight edges and inherits the four-clique prohibition.

**Lemma.** Every finite simple graph with at most eight edges and no clique of order four has a proper three-coloring.

Suppose otherwise, and choose an induced subgraph $H$ minimal by its number of vertices among those without a three-coloring. Each vertex of $H$ has degree at least three. A vertex of smaller degree could be deleted, and a three-coloring of the remainder would leave an available color for that vertex. The degree sum is at most 16, so $H$ has at most five vertices. Minimum degree three forces at least four. On four vertices $H$ must be complete. On five vertices its complement has maximum degree at most one, so its edges form a matching. If that matching has zero or one edge, four of the original vertices form a clique. If it has two edges, color the two endpoints of each missing edge alike and give the remaining vertex a third color. Each possibility contradicts the choice of $H$, proving the lemma.

Apply the lemma to the graph outside $S$ and give every vertex of $S$ a fourth color. In particular, every four-clique-free 5-critical graph with at most 28 edges has independence number at most four.

## Consequence for the normalized profiles

The four size entries in each registered profile describe actual independent color classes after the distinguished vertex has been removed. They remain independent in the whole host. A class of size at least five therefore eliminates the profile directly, for every allowed arrangement of edges and marked neighbors.

| Host vertices | Registered profiles | A class has at least five vertices | Remaining profiles |
| ---: | ---: | ---: | ---: |
| 11 | 25 | 11 | 14 |
| 12 | 11 | 7 | 4 |
| 13 | 15 | 11 | 4 |
| **Total** | **51** | **29** | **22** |

The separate padded input `n10-any` has no prescribed color classes. Each row count includes each registered neighbor-count profile separately when class sizes repeat.

The checked Lean registry source has SHA-256 `17dd3c6a05dfbb09893000ec877c596013eec686c0926325f1c50ab604a2ab2f`. Its 51 paired size and neighbor-count tuples, converted to the registry's `nN-AxB-…` case names, agree exactly with the named entries of the independent SAT manifest after removing `n10-any`. The manifest has SHA-256 `72acfaef5abf43050297c264da1f71b62016a0b60268584cd52487fcbefa6e14`.

For an independent digest, sort the ASCII case names lexicographically and concatenate one per line with a final LF. The resulting SHA-256 is `160482d4f87e70814c3b86db3ac984d1b1e075a52a39c0538589573f070e5ed3` for all 51 structured profiles and `5c7840707bfb30959f354701ab24276e4ef0a3f17bc7a37f2148e5baff59838a` for the 29 eliminated profiles.
