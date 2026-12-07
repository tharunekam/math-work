# Small odd-degree leave components: exact classification

Research only, Erdős 552(ii), W9061569 G16. Let G be a finite simple
C4-free graph, A its adjacency matrix, g the degree vector, and L the
adjacency matrix of the leave (distinct pairs having no common neighbor).
A^2 = J + diag(g-1) - L; the W18 commutator is

    (AL-LA)_{ij} = (g_i-g_j)(1-A_ij).

W103's perfect-matching analysis and the G16 private-pair classification
are prerequisites, not new results here.

## Theorem

Every connected component of L of maximum degree at most two, all of
whose vertices have odd G-degree, is one of:

* K2 (the private-pair case);
* P4, whose two interior G-degrees equal D and whose two endpoint
  G-degrees equal D-2; its original induced graph is a P4 on the three
  edges 01,03,23 in leave-path order;
* C4, whose four G-degrees are equal; its original induced graph is
  one of the two alternating perfect matchings of the leave cycle.

In particular when the host's degree spread is at most one, P4 is
impossible. This applies without any global leave-parity assumption.

### Proof

G[N_G(i)] is a matching and isolated vertices, by C4-freeness. The
isolates are exactly the original neighbors which are leave neighbors
of i. Consequently in an odd-degree vertex of leave degree at most
two, exactly one incident leave edge is an original edge. A connected
component with maximum degree two is a path, cycle or isolate, and
an isolate is impossible. The original edges along the path or cycle
form a perfect matching, so its order is even.

Index the path or cycle consecutively, beginning with an original
edge 01. Put a_i=A_{i,i+1}, b_i=A_{i,i+3}. Thus a_i is one for even
i and zero for odd i. Indices are cyclic for cycles, and nonexistent
terms are zero for paths. Every distance-two adjacency A_{i,i+2}
vanishes: either a_i or a_{i+1} is one, and a distance-two edge would
give a common neighbor to the other (leave) edge. Therefore at each
unmatched consecutive edge i,i+1 the commutator gives
g_i=g_{i+1}. At distance two it gives

    a_{i+1}+b_{i-1}-a_i-b_i = g_i-g_{i+2}.              (1)

For cycles (1) implies g_i<=g_{i+2} on even indices and the
reverse on odd indices. Each parity class is a finite cyclic
sequence, so its degrees are constant. An unmatched consecutive
edge joins the parity classes; hence all degrees equal D.
For cycles of order >=6, (1) now forces b_even=0 and b_odd=1
because the b entries are bits. At order six symmetry identifies
b_i=b_{i+3}, impossible. At order >=8 the commutator at (0,4) is

    b_1 + A_{m-1,4} = b_0 + A_{0,5},

since the degrees are equal. Thus A_{0,5}=1. Edges
01,14,45,50 give an original C4, contradiction. For order four
the distance-two entries vanish, so the induced matching is exact.

For a path of order m>=4, the boundary instance i=0 of (1) says
-1-b_0=g_0-g_2. Both degrees are odd, so b_0=1 and g_0=g_2-2.
Reflection gives g_{m-1}=g_{m-3}-2. If m>=6, the unmatched
edges give g_1=g_2 and g_3=g_4; (1) gives g_1>=g_3 and g_2<=g_4.
Hence g_1=g_3. At i=1, (1) becomes 1+b_0=b_1, impossible.
Thus m=4, where the induced graph is precisely the claimed P4
and g_1=g_2. The order-two case has already been classified by G16.

## Cross-component rigidity

Any two C4 components of the above kind have a common original
degree D. Their cross adjacency is either zero or a permutation
matrix transporting one alternating matching to the complementary
matching on the other component.

Indeed for homogeneous components C,D' of sizes s,t, constant
original degrees d,e and constant leave degrees r,k, summing the
commutator over their cross block gives

    (k-r) B = (d-e)(st-B),                              (2)

where B is the number of cross original edges. For two C4 components
r=k=2, and B<st by C4-freeness. Thus d=e. The block X then
intertwines their two cycle matrices. Partition each cycle into its
two opposite pairs; the leave matrix is [[0,J2],[J2,0]].
Intertwining implies each of the four 2x2 subblocks has constant
row sums and constant column sums, the same number in opposite
blocks. This number is 0 or 1: a full subblock is a C4. Both types
cannot be 1, since a row would hit two leave-adjacent vertices.
Consequently X=0 or is a permutation preserving or swapping the
opposite parts. Let M,N be the internal original matchings. If X
is nonzero, the two permutation matrices MX and XN have disjoint
supports: otherwise the corresponding two cross endpoints share
two distinct common neighbors, one in each component. Hence the
transported matching is the other matching between opposite parts.

An odd private K2 and such a C4 also have no cross original edges,
and all their original degrees equal D. This holds even if the K2
endpoints initially have different odd degrees. Here is a proof
without assuming homogeneous degrees on the K2. Write u,v for its
endpoints and e_u,e_v for their respective numbers of original
neighbors in the cycle (at most two each). Sum the commutator
over j in the cycle for i=u,v. It gives

    2e_u-e_v=(g_u-D)(4-e_u),
    2e_v-e_u=(g_v-D)(4-e_v).

Because the degree differences are even, both left-hand sides
are even, so both e_u,e_v are even. Each is 0 or 2. If exactly
one is 2, the equation for the other gives -2=4*(even integer),
impossible. If both are 2, either equation gives 2=2*(even
integer), impossible. Thus both are zero and the equations give
g_u=g_v=D. This does not depend on the rest of the leave.

As a consequence, with p such C4 components, their 2p opposite
pairs have distinct endpoints and each has a unique common
neighbor outside all these components and outside all odd
private K2 components. The common neighbors can repeat across
components, but each exterior vertex w can serve at most
floor(g_w/2) pairs. This supplies the exact capacity inequality

    2p <= sum_{w outside the C4 and odd K2 components} floor(g_w/2).

For a regular host, the preceding component argument also implies
that a leave entirely made of such components cannot consist
of C4 components: its order would be divisible by four whereas
regularity forces N=D(D-1)+3, odd for odd D. A mixture of K2
and C4 is excluded by regularity of the leave.

## Scope

For N=q^2+q+1-t, even q,t with q-t>2 and original degrees q or
q+1, every leave component with maximum degree two consists of
odd-degree vertices: the two-step count gives leave degree
q-t+x at a degree-q vertex, where x is its count of degree-q
neighbors. Thus these components are exactly K2 or C4, with the
cross restrictions above. The graph may have no small leave
components, so this is a structural obstruction, not a proof of
the arbitrary-c infinitude statement or a prize filing.

Positive controls: the 5-vertex graph with edges 01,02,04,12,23
has a P4 leave component with degrees 1,3,3,1. A 10-vertex
C4-free graph with edges 01,23,04,24,15,35,06,17,28,39,
46,48,57,59,69,87 has two C4 leave components of degree 3
and a K2 of even original degree 4. These show the local cycle
and exceptional path cases are real, not simply parity artifacts.
