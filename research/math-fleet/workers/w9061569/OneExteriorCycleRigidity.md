# Rigidity of odd C4 leave families with exactly one exterior neighbor

Erdős 552(ii), W9061569 G16. This theorem builds on
SmallOddLeaveComponents.md at 7091d784bcb8aff629eea6ec6e1f42e1cf96b4a0.
It is an exact obstruction on actual C4-free host graphs, with no minimum
degree or global leave-degree assumptions.

**Theorem.** Let G be a finite simple C4-free graph with leave L joining
distinct vertices with no common neighbor. Let S be the union of a
nonempty family of p connected C4 components of L, all of whose
vertices have odd G-degree. Suppose every vertex in S has exactly
one G-neighbor outside S. Then p=2, every vertex in S has degree 3,
and G has order 10 or 11. Its induced graph outside S consists of
two nonadjacent hubs of degree 4 (order 10), or two nonadjacent hubs
of degree 5 joined to one further vertex of degree 2 (order 11).
Both orders are attained. In particular no such family occurs at
any order exceeding 11, irrespective of the degrees elsewhere.

## 1. Permutation quotient and even codegrees

By the preceding small-component theorem, all vertices in S have a
common odd degree D. Each C4 component C_i has internal original
adjacency one alternating perfect matching M_i. Between distinct
components the original cross block is either zero or a permutation
taking M_i to the other alternating matching of the target component.
Let Q be the graph on the p components with nonzero cross blocks.
Each original vertex in C_i has one internal matching neighbor and
one neighbor in each adjacent component of Q. By the hypothesis it
has one exterior neighbor, so Q is (D-2)-regular; D>=3.

The two opposite vertex pairs in C_i are nonedges of the leave, so
each has a unique original common neighbor. That neighbor cannot
lie in S, by the internal matching and cross-permutation property.
Each vertex in C_i has exactly one exterior neighbor. Thus precisely
two exterior vertices, distinct because adjacent leave vertices cannot
share a common neighbor, each see one opposite pair. Call their
unordered pair H_i. Every exterior vertex has zero or two neighbors
in each C_i, with the latter occurring exactly for H_i.

Write z_i for the vector (1,1,-1,-1) supported on C_i in cyclic
leave order chosen so M_i joins 01 and 23, and y_i for
(1,-1,-1,1). Both have zero sum and are killed by L.
Moreover M_i z_i=z_i and M_i y_i=-y_i. On their span the
other alternating matching is -M_i. The cross permutations
preserve this two-dimensional space (the zero eigenspace of the
cycle adjacency) and transport M_i to the other matching. Consequently
A z_i equals z_i on C_i, equals either y_j or -y_j on each adjacent
C_j in Q, and is zero elsewhere: at an exterior vertex the two
opposite entries cancel, or there are no neighbors.

The identity A^2=J+diag(g-1)-L gives A^2 z_i=(D-1) z_i.
For i != j, the inner product <A z_i,A z_j> is zero.
The contributions on C_i or C_j are zero since z and y are
orthogonal, and each common Q-neighbor contributes +4 or -4.
Hence the codegree of i,j in Q is even.

For two different components there are exactly 16 original
two-step walks between their vertices (every distinct cross pair
has one common neighbor). Walks with intermediate point in
either endpoint component contribute 8 if Q_ij=1, those in another
component contribute 4 per common Q-neighbor, and those outside S
contribute 4 per shared hub. Dividing by four gives

    4 = 2 Q_ij + codeg_Q(i,j) + |H_i intersect H_j|.      (1)

Thus the two-element hub pairs are pairwise either identical or
disjoint.

## 2. Equal-sized groups and the exterior quotient

Partition the components into k nonempty groups according to H_i.
The k distinct hub pairs are mutually disjoint; call their union
U, of size 2k. Every vertex outside S union U has no neighbor
in S. It must have a common neighbor with every vertex of S,
whose unique exterior neighbor is its hub. Such a vertex is
therefore adjacent to all hubs. There can be at most one such
vertex, since two would have at least two common neighbors.
Let epsilon be zero or one according to its absence or presence.

The two hubs in any given pair are nonadjacent: if they were
adjacent, an original vertex seeing the second hub would share
two neighbors with the first, namely the second hub and its own
internal matching partner.

Let x be a hub from group B, and i a component from another
group A. There are exactly four two-step walks from x to C_i.
Each neighboring component in group B contributes two, by the
permutation property. Each exterior neighbor of x in the hub
pair of group A contributes two. Therefore

    |N_Q(i) intersect B| + |N_G(x) intersect H_A| = 2.    (2)

Applying (2) to both hubs of B gives equal row degrees in the
cross block on the hub pairs. Reversing A and B gives equal
column degrees. Both row and column degrees must be equal,
and are zero or one (degree two would be a C4). Thus the hub
cross block is either zero or a perfect matching. Define T on
the k groups by the presence of this matching.

Equation (2) shows that between any two different groups every
component has exactly 2-T_AB neighbors in the other group.
Counting cross edges in both directions shows that the group
sizes agree, since 2-T_AB is positive. Denote their common
size by g (this is automatic if k=1).

For a hub x in the group of i itself, the analogous two-step
count has a contribution of two from the internal matching
of C_i, no contribution from exterior neighbors (the hub pair
is nonadjacent), and two per other adjacent component in the
same group. Hence each group induces a perfect matching in Q;
g is positive and even. Counting the Q-degree of a component
by these groups gives

    D-2 = 1 + 2(k-1) - deg_T(A).

In particular T is h-regular, where h=2k+1-D is even. The
original degree of every hub is H=2g+h+epsilon. The order is

    N=4gk+2k+epsilon.                                    (3)

Also, every two distinct vertices of T have at most two
common neighbors. Each common neighbor group gives a unique
two-step original walk starting at a fixed endpoint of the
first pair and ending in one of the two endpoints of the
second. Three such walks force two to end at the same
endpoint, contradicting C4-freeness. Counting ordered
two-step walks in T now gives

    h(h-1) <= 2(k-1).                                   (4)

## 3. Exact order obstruction

Each vertex of S has D-1 original neighbors inside S, each
of degree D, and its unique hub neighbor of degree H.
It has exactly two uncovered distinct vertices, so counting
distinct two-step destinations gives

    N-3=(D-1)^2+H-1,  or N=D^2-2D+H+3.                 (5)

If epsilon=1, the extra vertex adjacent to all hubs forces
each hub to have at most one hub neighbor (two would give
two common neighbors with the extra vertex). Since h is even,
h=0. Then D=2k+1 and H=2g+1, so (3) reads N=H(D-1)+1.
Using (5) yields

    (H-D)(D-2)=2.

Since D>=3 is odd, D-2 is a positive odd divisor of 2,
so D=3 and H=5, k=1, g=2 and N=11.

If epsilon=0, put K=2k, F=2g+1, e=H-D.
Equations (3) and (5) and the hub-degree formula give
N=KF=D^2-2D+H+3 and K+F=D+H.
Subtracting four times the product from the squared sum,

    (K-F)^2+7=(H-D+1)(H+3D-5).

The second factor is positive; hence H-D+1>0.
H is even and D is odd, so e>=1.
Subtracting the sum from the product and adding one gives

    (K-1)(F-1)=D^2-3D+4.

Using K=D-1+h and F=H+1-h gives the exact identity

    h^2-2h=e(D-2+h)+D-4.                                 (6)

But (4) gives h^2-2h<=D-3. Consequently e(D-2+h)<=1.
As e>=1 and D>=3, h>=0, this forces D=3,h=0,e=1.
Then H=4,k=1,g=2 and N=10. This proves the theorem.

## Positive controls and consequence for the remaining research

The explicit 10-vertex graph from the previous note, with edges
01,23,04,24,15,35,06,17,28,39,46,48,57,59,69,87,
has two qualifying C4 components (0,1,2,3) and (6,7,8,9),
and exterior hubs 4,5. Both hubs have degree four. Adding
vertex 10 adjacent only to 4,5 preserves C4-freeness (the
hubs previously had no common neighbor) and the two leave
components, giving the exact order-eleven control.

As a corollary, at every N>11 the permutation quotient on
the odd C4 leave components is (D-3)-degenerate: its maximum
degree is at most D-2, since every component needs at least
one exterior original neighbor per vertex. Any induced
subgraph of minimum degree D-2 would have degree exactly
D-2, which would give a nonempty family satisfying the
theorem's hypothesis. This rules out a regular induced core
at the maximum allowed quotient degree, including when D
is not the maximum original degree of the host.

This does not exclude C4-free hosts with larger exterior
degree on a component, with no such components, or with
regular leaves of large degree. It is not an asymptotic
Ramsey proof and no prize claim is made.
