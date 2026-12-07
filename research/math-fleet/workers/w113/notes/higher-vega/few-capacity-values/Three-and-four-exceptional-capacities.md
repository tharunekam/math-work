# Arbitrary capacities at four sites of either sixteen-site graph

Fix the original Vega graph of index three or the disjointness graph on the sixteen maximal Grötzsch signatures. Choose any four of the sixteen sites. Their capacities are arbitrary nonnegative reals, and all remaining sites have the same arbitrary nonnegative capacity. Then the normalized graph admits a physical half of unordered edge weight at most **$39/2000$**. With three freely chosen sites the corresponding bound is **$19/1000$**. These include all zero-coordinate faces of each indicated family.

For a finite graph mapping onto a subset of the template, use its normalized fiber counts as the capacities. The requirements refer to all sixteen fields, including empty fibers. Inside nonempty fibers distribute the chosen mass among original vertices. Concavity of the edge count along a transfer between two fractional vertices yields an ordinary floor half at the same bound, with the usual factor $n^2$.

## The capacity cones

For a chosen exception set $E$, the groups are its singleton sites and the complementary group of ordinary sites. The coordinates record mass per site within a group. If $g$ is a group then its contribution to the total is $|g|x_g$. Restrict to independent mass at most $41/100$ by imposing, at every maximal independent set $I$, the homogeneous inequality
$$
 \sum_g (41|g|-100|g\cap I|)x_g\ \ge 0.
$$
When the largest independent mass $\alpha$ lies between $41/100$ and $1/2$, Theorem 3.6 gives $\frac12\alpha(1/2-\alpha)\le369/20000$. An independent set of mass at least one half gives cost zero. Thus this outside region already satisfies both stated bounds. [Razborov, Theorem 3.6](https://doi.org/10.1070/SM9615)

To enumerate the cone, start with its coordinate rays and successively intersect it with each defining halfspace. Two old extreme rays of opposite sign contribute a new ray precisely when their smallest common old face contains no third ray. The checker determines this condition from their common tight rows and obtains the new primitive ray by cancelling the two row values. This is exact because a pointed two-dimensional face has exactly two extreme rays. The surviving old rays and these new ones generate the entire intersection, including its boundary.

A terminal record gives a fixed lottery of physical half selections. The verifier rebuilds the choices at every cone ray, tests each physical half mass and box bound, and checks the expected mixed coefficient against the stated cap at every pair of rays. The same barycentric coefficients that interpolate the capacities interpolate each of the physical halves, so the expected bound extends to the entire cone. Where needed, one may first cone a vertex to every opposite facet. The checker identifies all opposite facets from the original defining rows and checks that the children cover them.

| Host and free sites | Labelled choices | Inequivalent choices | Certified leaves | Exact mixed tests |
| --- | ---: | ---: | ---: | ---: |
| Original Vega, 3 | 560 | 169 | 172 | 10,414 |
| Marked graph, 3 | 560 | 70 | 70 | 5,090 |
| Original Vega, 4 | 1,820 | 522 | 579 | 134,171 |
| Marked graph, 4 | 1,820 | 208 | 208 | 68,631 |

Run the standalone verifier in this directory, passing either `three-exceptional-capacities.json` or `four-exceptional-capacities.json` as its argument. The entire packet was replayed in integers from the original graphs. The coarser rational bounds in the theorem cover both the checked cone and the independence calculation. All fiber, automorphism and support computations use the same physical adjacency.
