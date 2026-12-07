# The 22-point projection excludes order eleven

Let a Steiner design with parameters $2\text{-}(66,6,1)$ have a parallel class of eleven groups and an order-three automorphism preserving each group, with two three-cycles in every group. Collapse each three-cycle to one point and each orbit of transversal blocks to one six-subset. **The resulting 22-point incidence structure has no automorphism of order eleven.** This applies in particular to the direction design at the fixed point of an order-three automorphism of a 133-point geometry satisfying the original plane condition. The conclusion concerns the full symmetry group of the projection, including symmetries that would fail to lift to 66 points.

The [seventeen-support obstruction](physical-minimum.md) counts the distinct supports among the eleven groups. The argument here allows every possible group-support distribution.

## Why only four cyclic orbits are possible

A block outside the parallel class meets six distinct groups. Such a block cannot be fixed by the order-three automorphism, since this would fix its unique point in each occupied group. The 132 transversal blocks therefore have 44 orbits. The images of two distinct orbits have at most three common points. If they share $s$ three-cycles, the nine pairs of physical blocks between these orbits have a total of $3s$ common points, and any two blocks meet in at most one point. In particular, the 44 images are distinct.

Two points of the 22-point projection from different groups occur together exactly three times. Their nine physical cross-pairs each occur in exactly one block, while a transversal block orbit meeting the two cycles covers three cross-pairs. The two points of the same group never occur together. Thus the eleven groups are intrinsically determined by the projected incidence table.

An order-eleven symmetry must cycle all eleven groups. If it fixed every group, the induced action would consist of order-at-most-two interchanges inside groups. Following the symmetry around the eleven groups gives coordinates $(i,e)$ with $i\in\mathbb Z/11$ and $e\in\{0,1\}$, in which its generator acts by $(i,e)\mapsto(i+1,e)$. Every six-subset has an orbit of length eleven, so the 44 blocks comprise four cyclic orbits.

For each of the twenty cyclic orbits of cross-group pairs, a single representative block contributes the number of its fifteen pairs lying in that orbit. The four orbit representatives must contribute exactly three in each coordinate. Pairwise intersection at most three must hold within each orbit and between distinct orbits. Exhaustion gives the following counts.

| Object | Count |
| --- | ---: |
| Allowed length-eleven candidate block orbits | 2,458 |
| Compatible unordered pairs within pair capacities | 1,268,726 |
| Four distinct orbits with complementary pair totals after the two internal checks | 522 |
| Four-orbit sets passing all intersection checks | 440 |
| Classes under nonzero group multipliers and simultaneous bit interchange | 22 |

All 22 classes have size twenty for the last action. This quotient only identifies explicitly equivalent projections.

## A linear contradiction for each class

Give each projected point $u$ a coordinate on its physical three-cycle in which the original order-three element acts by adding one. For a projected block $h$, choose one of its three physical representatives and write $x_{h,u}\in\mathbb F_3$ for the coordinate of its point over $u$. These give 264 independent variables before incidence equations are imposed. If a cross-group pair $u,v$ occurs in blocks $a,b,c$, the differences $d_h=x_{h,u}-x_{h,v}$ for those three blocks must be the three distinct elements of the field. They obey

$$
d_a+d_b+d_c=0,\qquad d_a-d_b\ne0.
$$

For every one of the 22 possibilities, a linear combination of the 220 equations forces one required difference $d_a-d_b$ to vanish. The conclusion follows with no symmetry hypothesis on the individual labels. In eighteen classes all 220 differences vanish formally. The four other classes have respectively 121, 99, 66 and 99 forced equalities for the chosen ordering of occurrences.

The [certificate](cyclic-binary-shadow-receipt.json) gives four representative masks and an explicit identity for every class. Bit $2i+e$ is the point $(i,e)$. Develop each base mask for eleven translations in the displayed order. Order the cross-group pairs lexicographically and their three occurrences by developed row index. The field `pair` is the zero-based index of the forbidden equality. The signed, one-based entries under `combination` refer to the 220 sum equations with coefficient $+1$ or $-1$.

Run the [search](cyclic-binary-shadow.mjs) with `node cyclic-binary-shadow.mjs`. The [independent replay](cyclic-binary-shadow-replay.mjs) uses a different point-pair orbit encoding, develops every qualifying table, checks every pair multiplicity, and verifies all 22 identities by adding integer coefficient vectors modulo three. Run it as `node cyclic-binary-shadow-replay.mjs` beside the receipt.

Order seven can also be excluded directly. Such an automorphism would have to move seven groups and fix the other four. A fixed transversal block must use a union of group orbits, and six groups cannot be chosen this way. The 44 blocks cannot form a union of seven-element orbits. Since the group on the 22 points embeds in the group of permutations and interchanges of eleven two-point groups, **only 2, 3 and 5 can divide the order of the projected automorphism group**. This restricts the direction structure of the specified order-three geometry. Existence of the original geometry is open in this work.
