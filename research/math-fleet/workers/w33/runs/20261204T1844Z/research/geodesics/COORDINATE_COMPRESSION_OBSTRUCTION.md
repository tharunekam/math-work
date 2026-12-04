# Coordinate compression creates squares in exact cube maximizers

Split a square-free H⊆Q_n in direction j, with transverse facets A,B on
Q_(n−1) and vertical sites S. Whole-coordinate sorting moves both horizontal
edges to their existing locations when both are present and moves every
singleton horizontal edge to the receiving facet. Its outputs are U=A∪B
and K=A∩B, with S unchanged. The mixed-square test is unchanged because
the set of common horizontal edges is still K. The transmitting facet
K is square-free. Sorting is legal exactly when U is square-free.
Either choice of receiver has the same test.

## Smallest example and a sharp shared-orientation bound

The first failure occurs in dimension three. A four-edge example puts
two opposite edges of a Q2 in one facet and its other two in the other
facet, with no vertical edges. Their union is a full square. Dimension
two cannot fail because its receiving facet is one-dimensional and the
mixed-square test is unchanged. Four edges are also the smallest possible
number for any failure.

Every exact Q3 maximum fails in every axis and either receiver. The six
cube faces must each have an omission, and each omitted edge meets two
faces, giving a nine-edge upper bound. To attain it, write a,b,c,d in
cyclic order on the transverse Q2. Put ab,ad,bc in A and ab,ad,cd in B.
Retain the three verticals at b,c,d. Both facets are paths and their
common edges meet a, whose vertical is absent. Thus the graph is square-free.
In any nine-edge maximum each face has exactly one omission. Two corresponding
horizontal edges in different facets cannot both be omitted, since they
share a mixed face. Hence U is the full Q2. Even sorting only the direction
of the receiving facet's sole omitted edge moves exactly that one edge
down and creates a square. Each directional indicator of a Q3 maximum
individually has just one negative site, so it can still be unate in
direction-dependent polarities.

Suppose on a set J of m axes there is one shared orientation of those
bits making f_i nondecreasing in every other bit of J for all i∈J.
Fix the other n−m bits. If two upward edges from a vertex are present,
both opposite edges are retained by monotonicity. Thus every vertex
except the top contributes at most one upward edge, and the top
contributes none. Writing p_i for the i-edge density gives

    Σ_(i∈J) p_i ≤ 2(1−2^(−m)).

In particular no four axes of marginal at least one half admit this
shared orientation. For m=n the edge count bound 2^n−1 is sharp.
From each non-top vertex retain the edge flipping its first zero to one.
Its i-edge indicator is the product of the bits preceding i, and its
edges form a tree directed toward the all-ones vertex.

## The receiver has an exact influence formula

Write L_d=d2^(d−1), M_d=ex(Q_d,C4), ρ_d=M_d/L_d and ρ=e(H)/L_n.
Use I_ij=P(f_i(x)≠f_i(x+e_j)). The OR of a random paired horizontal
column has mean p_i+I_ij/2, since either member is one with average
probability p_i and the excess is half the disagreement probability.
Consequently

    ρ(U_j) = (Σ_(i≠j) [p_i+I_ij/2])/(n−1),
    E_j ρ(U_j) ≥ w_n(ρ) := ρ + (nρ²−ρ)/(2(n−1)).                         (1)

The second inequality uses Σ I_ij≥E[D(D−1)]≥n²ρ²−nρ, with D the
retained vertex degree, from UNATE_INFLUENCE_AND_COMMON_FACET_BOUND.md.
Let q be the fraction of axes on which sorting is illegal. Since a
legal receiver has density at most ρ_(n−1) and any receiver has density
at most one, for n≥3

    q ≥ [w_n(ρ)−ρ_(n−1)]_+/(1−ρ_(n−1)).                                  (2)

For 2≤r≤n−1, a uniformly chosen r-face from a uniformly chosen receiver
has the same expected density as the receiver. A square-free r-face has
density at most ρ_r. If an r-face is bad, at least one of its
B_r=binom(r,2)2^(r−2) two-faces is a square. The union bound gives

    P(random transverse two-face is full in U_j)
      ≥ [w_n(ρ)−ρ_r]_+ / [(1−ρ_r) B_r].                                   (3)

Here j, the two transverse axes, and the remaining fixed bits are
sampled uniformly. Equivalently a random oriented three-cube produces
a new receiver square. No independence of the two-face events is needed.

Let λ=lim ρ_n, which exists by restriction averaging and is at least
one half from the construction retaining alternate Hamming-rank boundaries.
If ρ(H_n)→λ, (2) gives liminf q≥λ²/[2(1−λ)]≥1/4. Choosing a fixed r
with ρ_r<λ+λ²/4 in (3) also gives a positive limiting probability of
a newly full two-face. Neither conclusion needs a published density bound.

Even arbitrary sequences with liminf ρ(H_n)≥1/2 have liminf w_n(ρ)≥5/8.
The known bound λ≤0.60318<5/8 therefore makes (2) and (3) positive here
as well, with liminf q at least (5/8−0.60318)/(1−0.60318)>1/20.
Only an independent bound below 5/8 is used in this extension.
[R. Baber, Turán densities of hypercubes](https://arxiv.org/abs/1201.3587)

## Edit distance and exact maximality

For any square-free j-sortable target G, each change to the projected
union requires at least one edge in H△G. Thus

    |H△G| ≥ [e(U_j(H))−M_(n−1)]_+.                                         (4)

This allows arbitrary edits of H and includes j-nested targets. A
deletion repair after sorting must delete at least the same number
of receiving edges. Average (4) over j and divide by L_n to obtain
at least [(n−1)/(2n)] [w_n(ρ)−ρ_(n−1)]_+. For an asymptotically
extremal sequence the limiting lower bound is λ²/4, in full-cube
edge-density units.

If H is an exact maximum then |S|=α(K), the vertex independence number
of the common facet graph. Replace its two facets by any square-free
F and K, then choose a maximum independent vertical set in F∩K. This
is square-free and optimality gives, for every such F,

    e(U_j)−e(F) ≥ α(F∩K)−α(K) ≥ 0.                                         (5)

Taking F to be an extremal transverse cube graph gives e(U_j)≥M_(n−1)
for **every** axis. If j is sortable its receiver is therefore exactly
extremal. Put a_(n−1)=nρ_n−(n−1)ρ_(n−1). Cloning an extremal facet
and taking one parity class of verticals gives a_(n−1)≥1/2. From (1)
every sortable axis of a true maximum consequently obeys

    Σ_(i≠j) I_ij = 2(p_j−a_(n−1)) ≤ 1.                                     (6)

This is a necessary condition on an individually sortable axis. The
average obstruction does not imply that no such axis exists in every
large true maximum.

## An above-half regular family far from every sortable axis

For even n≥4 use the prior paired-coordinate graph
G_n=F_n∪L_n from ../overlap/regular-star-odd-edit-obstruction.md.
Its density is 1/2+1/n and its full-direction replacement properties
are established in ../overlap/facet-cloning-regular-family-direction-optimality.md.
In F_n the direction selected from each pair is the parity of all bits
outside that pair. Flipping j reverses this selector in each other pair,
so every one of the n−2 directions outside j's pair is full in U_j(F_n).
Its sole remaining partner direction has density one half and is
unaffected by j. Therefore, uniformly for all j,

    ρ(U_j(G_n)) ≥ 1−1/[2(n−1)].

By (4) the normalized distance from this graph to any j-sortable class
has liminf at least (1−λ)/2. This family supplies a positive, vanishing
surplus and a strong obstruction even under its verified local normal
forms. Exact unrestricted global maximality of these particular graphs
is not assumed.
