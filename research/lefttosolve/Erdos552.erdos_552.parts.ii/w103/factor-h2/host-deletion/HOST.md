# Deleting vertices from a fixed regular host

Let G be a quadrilateral-free graph on p² vertices, regular of degree p−1.
Suppose a subgraph on n>0 vertices has regular degree k=p−1−r, with r≥0.
Let s=p²−n count the unused vertices and let E count the ordered edges
induced by them. Thus E is twice the usual number of induced edges.

Double-counting host edges incident with the unused vertices gives
s(p−1)≤E+nr. Every surviving vertex can lose at most r incident host
edges. Applying the rectangle-free matrix inequality to the adjacency
matrix on the unused vertices gives E²≤s(E+s(s−1)). These are exact
integer inequalities with no threshold on p.

The nonempty factor satisfies k(k−1)+1≤n, by the same second-moment
bound. In particular s≤(2r+3)p. Let L be any nonnegative integer with
L²≥(2r+3)p. When 2(L+2)≤p, the two inequalities imply

    s ≤ r(p+2L+4).

Indeed E≤s(L+1). Substituting this into the boundary bound and using
s+n=p² gives (p−L−2)s≤rp². Since p≥2(L+2), multiplying
rp+2r(L+2) by p−L−2 gives at least rp². This proves the assertion.
One may take L to be the ceiling of the square root of (2r+3)p.

For fixed r, a regular subgraph of this host therefore has at least
p²−rp−O_r(√p) vertices as p grows. The construction in PrimePartial.lean
reaches p²−rp for positive even k and odd prime p. The gap left between
these host-specific bounds is sublinear in p. Other quadrilateral-free
hosts fall outside this argument. These bounds give no excluded order for
unrestricted graphs and do not resolve Erdős 552(ii).

HostDeletion.lean uses actual graph adjacency on the disjoint sum of the
unused and surviving vertex sets. Its fixed_host theorem counts both cut
directions, inside bounds induced edges, small_order bounds the factor,
and affine_host_cap combines the estimates. All five printed statements
were checked by Lean 4.33.1.
