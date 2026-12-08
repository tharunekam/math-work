# Generic finite-rank sections and ordered lower-face constraints

Written ZFC continuation of SectionRestrictedHomology.md, 2026-12-08.
This is a finite-rank **trivial transport** optimization and necessary
condition for Erdős 595; it is not a solution or a Lean receipt.

## 1. A single generic system optimizes all finite-rank trivial systems

Fix a total order on the vertices of a graph G, a positive integer d,
and a characteristic p (zero or prime). Let F be its prime field.
For each vertex x and 1 <= i <= d take independent indeterminates
X_{x,i}, and let K = F(X_{x,i}: x in V, 1 <= i <= d). Use identity
transport on K^d and the section s_x=(X_{x,1},...,X_{x,d}).
The selected-boundary map B_d has one column per triangle x<y<z,
with entries s_x, -s_x, s_x at xy,xz,yz respectively (and zero
at all other edges). This is the exact selected boundary of
SectionRestrictedHomology.md, condition (S) with finite incoming span.

For every finite set of triangles A, its column rank is maximal among
all trivial systems of rank at most d over *any* field L of the same
characteristic, with arbitrary nonzero sections. To see this, embed
L^r into L^d for r<=d and view its section coordinates as values
of the X variables. Every minor is a polynomial over F. A minor
nonzero at this assignment cannot be the zero polynomial, so is
nonzero in K. The argument does not require evaluating arbitrary
rational functions (whose denominators might vanish): only polynomial
minors are evaluated. It also applies when L is smaller than K.

For an arbitrary, possibly infinite, set A of triangles, choose a
column basis for the specialized system over L. Every finite subset
of this basis is independent over K by the minor argument, hence the
whole basis is independent over K. Extend it to a column basis for
B_d on A. For each system, the cardinal of the complement of its
column basis is exactly the dimension of its kernel: subtract the
unique finite basis expansion of each nonbasis column from that
column's coordinate vector. These kernel vectors are independent by
their distinct nonbasis coordinates, and span by subtraction. Thus

  dim_K ker(B_d restricted to A) <= dim_L ker(B_special restricted to A).

This compares kernel dimensions without subtracting infinite cardinals.
In particular, for each edge subgraph of G, the generic section
minimizes selected nullity simultaneously for all trivial transport
systems of the given rank bound and characteristic. A face set meeting
all nonzero specialized cycles also meets all generic cycles, because
independence of its complementary columns transfers. The generic
kernel need not be a literal subspace of the specialized kernel;
neither individual active-face membership nor arbitrary specialization
of rational functions is claimed to transfer.

Combining with SectionRestrictedHomology.md gives a concrete test:
if the generic nullity is at most the continuum for some d and
characteristic, G is countably triangle-coverable. Conversely, if
some rank <=d trivial system certifies G by that nullity bound, this
one canonical generic system certifies it too. The same statement holds
with a bound 2^mu for any infinite palette mu. Thus, once an order
is fixed, searching arbitrary scalar coordinates and extension fields
cannot improve this entire finite-rank trivial-transport certificate.
This does not optimize nontrivial transports or variable ranks.

## 2. Ordered constraints on every generic cycle

Every collection of at most d distinct section vectors s_x is
linearly independent: its first k rows, for k vectors, have a determinant
with distinct monomials and coefficients +/-1. This works in every
characteristic, including 2.

Take a nonzero finitely supported vector c in ker B_d and let A be
its nonzero face support. For an edge uv, u<v, define M(uv) as the
set of least vertices of triangles in A incident to uv. If a triangle
x<u<v in A uses uv as its upper edge, then x occurs in M(uv), and
the coefficient of s_x in the boundary equation at uv is precisely
c_{xuv}, since no other triangle incident to uv has least vertex x.
The other possible least vertices are u (from triangles with third
vertex >u distinct from v) and other vertices below u, each occurring
at most once except u. If |M(uv)|<=d, independence would force
c_{xuv}=0. Therefore every upper edge of a face in A satisfies

  |M(uv)| >= d+1,

and has at least d distinct third vertices below u in A. If there
are no incident faces in A with minimum u, it has at least d+1
such lower third vertices. In a K4-free graph these common neighbours
are pairwise nonadjacent. This is an ordered, directed multiplicity
condition, not just a lower bound on the total number of incident faces.

Additionally let a be the least vertex occurring in A. All faces
through a have least vertex a. In every spoke-edge equation at a,
the common nonzero coefficient vector s_a factors out. The remaining
scalar equations are precisely the oriented vertex-incidence equations
in the link at a: the coefficients of faces a<x<y give a nonzero
finite signed graph 1-cycle there (sign reversed globally if desired).
It follows that the link support at a contains an undirected cycle.
For K4-free G its length is at least four. This applies to the same A
as the lower-face constraint above, not to a separate finite family.

## 3. Consequence for the infinite question and limitations

In any countable colouring of a hypothetical Erdős 595 witness,
some monochromatic edge graph J is itself not countably coverable,
since otherwise one could combine the countably many refinements.
For this SAME J, for every total vertex order, every positive finite
d and every characteristic, the generic selected kernel has dimension
strictly greater than the continuum by SectionRestrictedHomology.md.
Every face set of size at most the continuum can be avoided by some
nonzero finite cycle: restriction of the kernel to such coordinates
has dimension at most the cardinal of the face set because all
vectors are finitely supported. Its kernel is therefore nonzero.
Consequently the ordered lower-face constraints and the minimum-link
cycle of Section 2 hold on a finite monochromatic face family avoiding
any prescribed set of at most continuum faces. The same conclusion
holds in any noncoverable edge subgraph.

For a least-cardinality witness of vertex cardinal kappa, the generic
selected nullity equals kappa for every order, d and characteristic,
by the arbitrary face-charge argument. There is no inference from the
existence of such finite configurations separately to the existence
of a single witness. In particular these necessary conditions do not
supply the missing all-colourings construction in ZFC.

Verification: elementary polynomial-minor, finite-support linear algebra
and graph incidence arguments written out above. No machine verification,
independent review or new canonical original submission is asserted.
