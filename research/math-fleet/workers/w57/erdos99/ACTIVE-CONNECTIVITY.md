# Two-vertex connectivity of a contact-maximal diameter optimizer

Suppose an $n$-point planar diameter optimizer exists, with $n\ge3$, minimum separation one and diameter $D$. Among all such global optimizers choose $A$ with the greatest number of unordered unit pairs, then with the greatest number of unordered diameter pairs among these choices. Both maxima are attained because each count takes values in the finite set of integers from zero to $\binom n2$. No assumption on triangles is necessary. Form the graph $G$ on $A$ by joining distinct sites whose distance equals one or $D$. Then $G$ is connected and deleting any single vertex leaves it connected. In particular, every site outside all diameter pairs has at least two unit neighbors.

If $D=1$, all distinct pairs are adjacent and the assertion follows immediately. Assume $D>1$ below.

## How an extra tight pair gives a contradiction

Label the original sites. Along a continuous motion preserving **all** their original unit and diameter edge lengths, impose the closed inequalities $1\le d_{ij}\le D$ on every other pair. Initially these inequalities are strict, since there are finitely many omitted pairs. If a motion reaches an infeasible configuration, take the first time one of the omitted inequalities is an equality. Finite continuity gives such a time strictly after the start while every pair is still feasible. The old unit and diameter witnesses ensure attained minimum distance one and diameter $D$. The lower bound prevents coincidences, so cardinality is $n$. Thus this is another global optimizer. The new unit pair increases the primary objective, or, if only new diameter pairs arise, the unchanged unit count and larger diameter count increase the secondary objective.

Equivalently, on any connected parameter space of motions preserving every old active edge, the set of feasible parameters is closed. Maximality means no new equality can occur at a feasible parameter. Finiteness of the omitted pairs and strictness there make that same set open. A feasible starting parameter therefore forces feasibility everywhere. This formulation also applies to an arbitrary continuous motion of the same bar framework.

## Disconnected graph

If $G$ is disconnected, choose a nonempty component $C$ with a nonempty complement. Every cross distance starts strictly between one and $D$, while all old active edges lie entirely on one side. Translate all sites of $C$ by the same vector, leaving the complement fixed. A sufficiently long translation makes a chosen cross distance greater than $D$. The continuous translation from zero reaches a new equality as above, a contradiction.

## Cut vertex

If $v$ is a cut vertex, take a component $C$ of $G-v$ and another such component $C'$. Since $G$ is connected, each has a neighbor of $v$. Pick $u\in C$ and $w\in C'$ adjacent to $v$. Rotate $C$ rigidly around $v$ while fixing all other sites. Every old active edge within $C$ or outside $C$ is preserved, as is every edge from $C$ to $v$. Every cross pair from $C$ to the remaining sites outside $C\cup\{v\}$ is initially strict by the definition of a component of $G-v$.

Both radii $|u-v|,|w-v|$ belong to $\{1,D\}$. If both equal one, some rotation makes $u$ coincide with $w$, violating the lower bound. If at least one equals $D$, some rotation places the two radius vectors in opposite directions, making $|u-w|=|u-v|+|w-v|>D$. Either rotation is reached along a continuous path of rotations from the identity. An extra cross equality follows, again contradicting maximality. This proves the claim.

For a site $p$ incident to no diameter edge, all of its neighbors in $G$ are unit neighbors. If its degree were zero, $G$ would be disconnected. If its only neighbor were $q$, deleting $q$ would isolate $p$ from at least one other site. Thus its unit degree is at least two. For $D>1$, every unit-degree-one site is consequently a diameter endpoint. Such endpoints are extreme points of the convex hull, and separation and the Cauchy perimeter formula bound their number by $\pi D$.

The result supplies a representative with a two-vertex-connected active graph, even when the optimal configurations form infinite families. It does not assert connectivity of the unit-only graph. Jeong's Theorem 11 proves unit-only connectivity of *every* optimizer under the additional hypothesis that finitely many congruence classes occur. [Jeong, §4.5](https://hexagonmath.org/pdf/2612.00324v1)

For a hypothetical cardinality at which every optimizer is triangle-free, the representative above is triangle-free. Two distinct unit neighbors can already pin a single site when both are fixed, even if their directions lie in an open half-plane. Two-vertex connectivity therefore leaves a gap to the FP19 interior fan and Maxwell row-count inequalities.
