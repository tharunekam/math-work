# Geometric screening in the first remaining factor dimension

Dimension four is the first in which a genuine rationally independent simplex-boundary family can possibly have modular rank less than half its size. The following improves the unconditional lower vertex limit of GEOMETRIC-RANK.md to 78. A candidate on arbitrarily many vertices must also have a ridge of degree at least 18. The full projective-linear symmetry considered below cannot produce any such candidate at any odd field order.

## Three-incidence cycles

Start with a rationally independent family of 4-simplices, retaining every tetrahedral ridge coordinate. As before peel a ridge of degree one or two whenever one occurs, removing at most twice as many columns as reserved pivots. On the current simplices form the bipartite incidence graph between the degree-three rows and the columns meeting them. If it has a cycle, take one of shortest length, written as k row vertices alternating with k column vertices. The length is at least six: two distinct tetrahedral ridges belong to at most one common 4-simplex. Each cycle row has one further neighboring column. These further columns are outside the cycle and pairwise distinct. A further neighbor on the cycle would give a chord, hence a shorter cycle. If a single outside column met two cycle rows, using the shorter of the two row-to-row arcs and the two-edge outside path would give a strictly shorter cycle (for k at least three). Thus the k rows have a signed identity submatrix on those further columns. Their supports lie within a set of exactly 2k columns. Delete these 2k and reserve their k independent rows, which vanish on all future columns.

Repeat both operations. In the final nonempty core write f for its column count, h for the number of its nonzero rows, a for the degree-three row count, and D for a bound on the maximum ridge degree. The graph on the a degree-three rows and all f columns is a forest with 3a edges, so $a\le f/2$. If no row has degree at least four the same edge count would contradict $h\ge f$, so assume $D\ge4$.

For $4\le t\le D$, concavity gives $t/(4+t)\ge(t+D)/(2(4+D))$. At t=3 the shortfall from this affine function is $(D-3)/(14(4+D))$. The geometric vertex-order pivot lower bound on the core is consequently
$$
\operatorname{rank}_{\mathbb F}\partial_4\ \ge\
\frac{5f+Dh}{2(4+D)}
-\frac{(D-3)f}{28(4+D)} .
$$
Already $h\ge f$ gives the half-rank comparison when $D\le17$. With m vertices take the upper bound $D=m-4$ and use $h\ge mf/(m-4)$ proved in GEOMETRIC-RANK.md. The displayed expression is at least $f/2$ for $m\le77$. The previous peeled blocks each cost at most two columns per reserved pivot, proving the assertion for the initial family. This argument may also use the true maximum degree if smaller than m-4, together with the original vertex count in the bound on h.

## Unions of projective-line orbits

Let a group act on the vertex set preserving a family of 4-simplices. Suppose the stabilizer of every four-element vertex subset has only even-sized orbits on its possible fifth vertices. Then every ridge of every invariant family has even degree. If there are degree-two rows, regard them as graph edges on facet columns. In every nontrivial connected component select rows of a spanning tree. They are field-independent, as can be seen by pivoting at leaves (arbitrary signed endpoints are allowed). Together the selected rows have rank at least half the number of columns in those components, and vanish outside the components. Delete all their columns at once. The deletion respects the group action, irrespective of the specific spanning trees selected. Iteration therefore preserves evenness. In any nonempty remainder all nonzero rows have degree at least four. The geometric vertex-order pivot bound is at least half its number h of nonzero rows, hence at least half its rational rank. Restoring the peeled component inequalities proves the field-rank comparison for all invariant families even if they have rational dependencies.

This applies to every $\operatorname{PGL}(2,q)$-invariant family of 5-subsets of the $q+1$ points of a projective line, for odd prime powers q. The stabilizer of four distinct points contains the Klein four group acting as their double transpositions: after normalizing the points to $\infty,0,1,t$, the generators $x\mapsto t/x$ and $x\mapsto (x-t)/(x-1)$ give the required group. The group has no fixed projective point. Otherwise conjugate a common fixed point to infinity, putting it inside the affine group. The multiplier map from the stabilizer into the cyclic multiplicative group would be injective on the Klein four group since the kernel consists of translations of odd characteristic. This is impossible. All orbits consequently have size two or four, as required.

The preceding argument was prompted by an exact screen of actual 5-set orbit unions. The reproducible calculation first normalizes each ordered triple to $\infty,0,1$, computes the orbit cardinalities by stabilizer counts, and reconstructs all four-set ridge degrees. It enumerates every union satisfying the full-simplex rational size cap, rejects $mf>(m-4)h$, and tests the exact rational lower bound $\sum_R t_R/(4+t_R)$. No further rank computation was needed in these four cases.

| q | Vertex count | Unions under size cap | Passed supported-row test | Least geometric rank fraction among those |
|---|---:|---:|---:|---:|
| 79 | 80 | 450743 | 29209 | 675/1328 |
| 83 | 84 | 545933 | 26269 | 23/45 |
| 89 | 90 | 2738151 | 156836 | 373/744 |
| 97 | 98 | 22011327 | 487159 | 1/2 |

The geometric lower bounds screen the indicated families. They neither produce a factor nor rule out non-invariant families on the same vertices.
