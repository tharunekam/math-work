# Distance-component reduction for the 70-vertex cage
Session sess-20261210-0059-a615. Mathematical derivation and finite diagnostic.
This is not a complete classification. The case of two connected distance
graphs remains open here, and the quotient enumeration is not yet a Lean proof.

Let B be the 35 by 35 incidence matrix, C = BBᵀ − 3I, D = J + 5I − C².
A prime denotes the analogous matrix on lines. The normalization and
distance lemmas establish that D,D' are binary, symmetric and 4-regular,
and DB = BD'. The point and line graphs C,C' are 6-regular.

## Equitable quotients

The real 4-eigenspace of D consists precisely of the functions constant
on every connected component: the sum of the squared differences over
edges is zero. The same holds for D'. The two spaces have equal dimension.
Indeed B maps the line space into the point space, and Bᵀ maps the point
space into the line space. These maps are injective on their respective
spaces. On a 4-eigenspace, C² = J+I. Splitting into constants and the
orthogonal complement gives only eigenvalues 6,1,−1 for C there, so
BBᵀ = C + 3I is nonsingular on that space; the dual argument is identical.
Alternatively C v = −3v and D v = 4v would imply 8v = Jv, impossible
because J² = 35J.

Write the point component sizes as a and the line sizes as b. Applying
B to line component indicators shows that each point in component i has
the same number N_ij of neighbors in component j. Similarly T_ji counts
in the opposite direction. Both quotients have row sum 3 and
a_i N_ij = b_j T_ji. On the component indicator bases, C acts as
M = NT − 3I and C' as L = TN − 3I. Consequently

    (M²)_ij = a_j + [i=j],    (L²)_ij = b_j + [i=j].

The diagonal entries of M,L are nonnegative, and a_i M_ii and b_i L_ii
are even (twice the numbers of internal collinearity edges).

Under the hypothesis that neither color has a distance clique of order 5,
every component has at least six vertices, so there are at most five
components per color. The adjacent quotients.js enumerates every partition
of 35 into that many parts at least six, both quotient row systems and
the displayed necessary conditions. Reordering the colors and equal-sized
point components only removes isomorphic choices. There are just two results:

1. a=b=(35), N=T=(3);
2. a=b=(14,21), N=T=((0,3),(2,1)).

## Why the (14,21) split is impossible

In the second case the two 21-vertex parts are joined by a perfect matching.
Use it to identify their coordinates. With the 14-vertex parts first,

    B = [ 0   F  ]
        [ Hᵀ  I  ],

where F,H are 14 by 21 binary matrices with all row sums 3 and all column
sums 2. Define A = FᵀF − 2I, E = HᵀH − 2I, X = A+E.
Both A,E are symmetric, zero diagonal and have row sums 4.

The off-diagonal (14,21) block of C² equals J because D has no edges
between the two components. Direct block multiplication gives

    (FFᵀ−3I) F + F E = J,  i.e.  F (X−I) = J.

Likewise the dual block gives H (X−I) = J. Left multiplying the two
identities by Fᵀ and Hᵀ and adding gives

    (X+4I)(X−I) = 4J.

No graph classification is needed. On constants X has eigenvalue 8.
On the other 20 dimensions it is symmetric with eigenvalues 1 or −4.
The zero trace equation is 8 + (20−m) − 4m = 0, i.e. 5m = 28.
This is impossible for an integral multiplicity m.

For a purely rational Lean version set Q = (I−X + J/3)/5. It vanishes
on constants because J has size 21, and Q²=Q follows directly from
X²+3X−4I=4J, XJ=JX=8J, J²=21J. Its trace is (21+7)/5 = 28/5.
An idempotent over the rationals has integral trace (rank of its image).
Equivalently, reduce the polynomial modulo 5: the restriction of X−I to
the sum-zero subspace squares to zero, so its trace vanishes, again
contradicting 28 modulo 5. A direct trace argument on all 21 coordinates
can use Y = X−I−(1/3)J, with Y²=0 modulo 5 but tr Y=−28.

The exact missing implication for the five-clique approach is therefore:
exclude simultaneous connectedness of the two distance graphs, or prove
directly that a five-clique exists on at least one color. The identity and
the enumeration do not by themselves prove this implication.
