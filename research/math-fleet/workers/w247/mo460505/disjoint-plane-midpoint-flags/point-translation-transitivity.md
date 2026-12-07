# Transitivity from 24 arbitrary point involutions

In the proposed 133-point Steiner geometry, **any 24 distinct point involutions generate a transitive subgroup**. Any 39 generate a primitive subgroup. The thresholds are sufficient conditions. Write $L_a(x)=ax$, with $aa=a$; this involution fixes just $a$.

## The two plane tables

For either STS(13), the [local verifier](translation-centers.cjs) computes the maximum number of points outside an even subset whose involutions preserve it.

| Size of the subset | 2 | 4 | 6 | 8 | 10 | 12 |
|---:|---:|---:|---:|---:|---:|---:|
| Maximum number of stabilizing centers | 1 | 2 | 2 | 1 | 3 | 1 |

Three centers occur precisely at complements of lines; the centers are the three collinear points. Each of the 52 ten-point cubic graphs supplied by the two systems and their lines is connected and nonbipartite, and every nontrivial edge cut has size at least three. Two of a line's matching colors give a single ten-cycle, or a four-cycle and six-cycle. These reproduce the [line-pencil](../plane-complement-matchings/) and [expansion](small-set-line-density.md) tables.

Suppose a nonempty proper even set $D$ in the full geometry is invariant under $L_a$ for all $a\in A$. All centers lie outside $D$, by parity of the number of fixed points. A plane meeting $D$ and containing a center cuts $D$ in a nonempty even invariant subset. The local table limits it to three centers, and those three must be collinear. Fix $b\in D$ and $a\in A$. Each of the thirteen planes on $ab$ holds at most two other centers. When it contains two, they form an internal line on $A$ with $a$. Different such planes give different lines. Thus the internal degree of every $a$ is at least $|A|-14$.

## Ruling out 24 centers

If $|A|\ge24$ we can retain exactly 24 centers. Every point of $A$ then has internal degree at least ten, so it misses at most three of the other 23 centers, where a miss means their product is outside $A$. Its miss count is odd. The 24-set carries at least eighty lines; the [density bound](small-set-line-density.md) with an eight-point cap would give at most 64. Choose a plane $P$ with $h=|U|\ge9$, where $U=P\cap A$. Write $Y=A\setminus P$.

If $h=13$, every one of the eleven points of $Y$ has at least ten neighbors in the exterior graph on $Y$, since its products with all but at most three of the thirteen plane points stay in $Y$. This gives an exterior eleven-clique, contradicting the [five-clique exclusion](../five-root-plane-obstruction/EXTERIOR-CLIQUES.md).

If $h=12$, the exterior graph on twelve vertices has minimum degree at least nine. For any adjacent $x,y$, their $t\ge6$ common neighbors induce a graph of minimum degree at least $t-3$. It contains neither a triangle (which gives a five-clique) nor a four-cycle, since such a cycle with $x,y$ would give an [octahedron](exterior-octahedra.md) with an extra edge. A graph of girth at least five and minimum degree $d$ has at least $1+d^2$ vertices by counting to distance two from a vertex. Here $1+(t-3)^2>t$, an impossibility.

If $h=11$, let $r,s$ be the omitted plane points. Every $u\in U$ other than $rs$ already misses two points of $U$, namely $ur,us$. Its odd miss count is at most three, so it misses exactly one point of $Y$. These ten centers include a line $L$, since an STS(13) cap has at most six points. The three matchings of $L$ have exactly three boundary edges at the 13-set $Y$. Off $L$ they act separately in the thirteen connected ten-point pencil graphs, each partial component consuming at least three boundary edges. There is exactly one partial component, since 13 is not divisible by ten, and at least one complete ten-point component. Together with $L$ that component gives a whole plane in $A$, already excluded.

If $h=10$, discard from $U$ the at most three products of pairs of omitted plane points. Each remaining center already misses three points of $U$, exhausting its allowance. At least seven points of $P$ therefore preserve the 14-point exterior set $Y$. They include a line. Its connected ten-point pencil parts preclude an invariant exterior set of size fourteen.

Every nine-point subset of either plane system contains a point missing at least four of its partners in the subset, as the local check verifies. Their products are in $P$ and outside $A$, also excluding $h=9$.

Every nontransitive permutation group on the odd total of 133 points has a nonempty proper invariant even set: take an orbit or its complement. This proves the transitivity assertion.

## Block systems

A set $E$ of size seven or nineteen contains at most two centers whose involutions preserve it. If three were collinear, their whole line and complete ten-point matching components give $|E|\equiv3\pmod {10}$, contrary to either size. Three noncollinear centers would generate a plane $H\subseteq E$. Indeed, otherwise $H\setminus E$ is a nonempty invariant even subset with three noncollinear centers, contrary to the table. This excludes size seven. At size nineteen the remaining six points outside $H$ are invariant under all three centers. The matchings of two centers on those six points have no common edge and consist of even cycles, so they form a single six-cycle. This cycle stays in one plane on the pair of centers. That plane contains the third center too, as the product of an exterior point with its image. It would be $H$ although it contains the six points outside $H$.

A transitive imprimitive group on 133 points would preserve a partition into seven blocks of size nineteen, or nineteen of size seven. Each center stabilizes the block containing it, and each block can contain at most two of the chosen centers. This bounds the number of centers in an imprimitive action by 38.

There is a second conclusion for the graph formed by the matching colors. A bipartite component must be disjoint from the centers, since each center has a loop in its own color. Its two sides are interchanged by every chosen involution. The [balanced-side bound](near-square-products.md) limits the number of such centers to fourteen. Thus every component formed by fifteen or more colors has an odd cycle, counting a loop as a cycle of length one.
