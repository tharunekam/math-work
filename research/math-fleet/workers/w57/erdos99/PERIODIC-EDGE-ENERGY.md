# Periodic Delaunay edge energy from full-lattice Hall deficit

2026-12-12 UTC. Bounded written continuation of w57-erdos99-20261205,
generation 5, from handoff 9446549a06089cc0b0eae4b6288c2035bc6bd013.
No exact root or Lean acceptance asserted. This extends STRICT-LATTICE-HALL.md
and the near-edge estimate in SATURATED-DELAUNAY-CAGES.md: no cage boundary
is needed, and even long Delaunay edges are controlled.

## 1. Local geometric lemma

Write a0=sqrt(3)/4, c0=2 a0. For a triangle T with all sides >=1
and circumradius R<=1, let A(T) be its area and delta(T)=A(T)-a0.
Then delta(T)>=0. Indeed the sine law gives every angle >=pi/6;
the largest angle gamma is in [pi/3,2pi/3], and its adjacent
sides a,b are >=1. Thus A(T)=ab sin(gamma)/2>=a0.

For any edge of length s<=sqrt(2),

    delta(T) >= (s^2-1)/15.                                  (1)

If this edge is not a largest edge, it is adjacent to a largest
angle, so delta>=a0(s-1)>=a0(s^2-1)/(1+sqrt(2)).
If it is a largest edge, put z=s^2, x,y the other squared side
lengths. On the box 1<=x,y<=z<=2, the Heron polynomial
16 A^2=4xy-(x+y-z)^2 is nondecreasing in x and y (partials
2(y+z-x), 2(x+z-y) >=0). Hence A>=B=sqrt(z(4-z))/4.
As B<=1/2,

    B-a0=(z-1)(3-z)/(16(B+a0))
        >= (z-1)/(16(1/2+a0))
        = ((2-sqrt(3))/4)(z-1) > (z-1)/15

when z>1; equality at z=1 is allowed. The other case also has
coefficient greater than 1/15.

In the smaller range s<=21/20, the same proof improves (1) to

    delta(T) >= (s^2-1)/8.                                   (2)

For the largest-edge case use 3-z>=759/400 and 16(B+a0)<15,
so (3-z)/(16(B+a0))>1/8. For the nonlargest case use
a0/(1+21/20)>1/8.

For an edge s>=sqrt(2) whose opposite angle theta<=pi/2,
write z=s^2 in [2,4] and p=ab for the adjacent side product.
The sine law yields sin(theta)>=sqrt(z)/2. We claim

    A(T) >= sqrt(z-1)/2.                                     (3)

If p>=sqrt(z), then A>=z/4>=sqrt(z-1)/2. Otherwise set
u=p^2<z. As a^2+b^2<=1+u and a^2+b^2>=z (theta<=pi/2),
u>=z-1. Write t=u-(z-1) in [0,1). Then
0<=a^2+b^2-z<=t. Heron yields
16 A^2 >= 4u-t^2 = 4(z-1)+4t-t^2 >=4(z-1).
This proves (3). With v=sqrt(z-1) in [1,sqrt(3)] and
beta=(2-sqrt(3))/4=1/2-a0, we have
v/2-a0-beta*v^2=(v-1)(a0-beta*v)>=0. Therefore

    delta(T) >= beta(s^2-1) >= (s^2-1)/15.                   (4)

The numerical coefficient uses beta>1/15, equivalent to
sqrt(3)<26/15, whose square is >3.

Now in a Delaunay triangulation with circumradii <=1, every
edge e has two incident faces T,T'. The sum of their opposite
angles is <=pi. If e has length >=sqrt(2), at least one of
those angles is <=pi/2, so (4) applies. If e is shorter,
(1) applies to both. In all cases

    |e|^2-1 <= 15(delta(T)+delta(T')).                        (5)

This controls long edges despite the limiting 1,1,sqrt(3)
triangle of area a0, where a one-face estimate fails.

## 2. Exact energy budget of a finite lattice replacement

Let L be a translated and rotated unit triangular lattice,
S a finite one-separated set and N(S)={l in L: dist(l,S)<1}.
Put g=|N(S)|-|S|. Replace N(S) by S. As in STRICT-LATTICE-HALL,
choose a period m(L-L) so large that all changed regions are
separated by >4, with all relevant edges and adjacent faces
embedded locally in the period torus (m>8 suffices for the latter).
The periodized packing has m^2-g sites in area c0*m^2.
Saturate this finite torus packing by adding h sites with unit
separation; the process terminates by the disk area bound.
At termination its covering radius is strictly less than one
(compactness and impossibility of adding even a point at distance
exactly one). Take a periodic Delaunay triangulation, with
cocircular polygons triangulated periodically. All face
circumradii are <1; all edges have length <2. Counting per torus
period, the vertex number is V=m^2-g+h and face number 2V
by Euler and incidence. Consequently the EXACT area identity is

    sum_T delta(T) = c0(g-h).                                (6)

In particular 0<=h<=g. Summing (5) over the edge orbits,
each face is counted exactly three times. We obtain

    sum_e (|e|^2-1) <= 45 c0 (g-h).                          (7)

The sum is over ALL Delaunay edges of the saturated period,
not merely short or original edges. It bounds the number
of edges of length >=1+rho by 45 c0(g-h)/((1+rho)^2-1)
for every rho>0. No estimate of the size of the period is needed
on the right.

Every original pair of length <sqrt(2) is a forced Delaunay
edge: its closed diametral disk cannot contain any other
packing site, since for a site x in that disk the sum of the
two squared endpoint distances is <=s^2<2. This holds after
saturation, as every site is one-separated. The empty closed
diametral disk gives a strict Gabriel edge, present in every
Delaunay triangulation. With the chosen large period distinct
original pairs represent distinct edge orbits.

For a matching M of original pairs of lengths <=21/20,
a face contains at most one matching edge. Apply (2) to each
of the two incident faces of each matching edge, and sum:

    sum_{e in M} (|e|^2-1) <= 4 c0 (g-h).                    (8)

For the entire graph E of original pairs of lengths <=21/20,
a face contains at most three edges, giving

    sum_{e in E} (|e|^2-1) <= 12 c0 (g-h).                   (9)

For disjoint almost-unit triangles one can use their *three*
edge gaps rather than selecting one edge. Such a triangle
is a Delaunay face: all three edges are forced and its
interior contains no other site. Indeed for a convex combination
x of its vertices with weights w_i, the identity
sum_i w_i |x-v_i|^2 = sum_{i<j} w_i w_j |v_i-v_j|^2
bounds the left side by (21/20)^2/3<1.
On the squared side box [1,(21/20)^2]^3 the area
partial is (y+z-x)/(16 A), where A<=sqrt(3)(21/20)^2/4<1/2
(the equilateral triangle maximizes area at fixed maximum side,
or use the nonnegative Heron derivatives). Thus the partial
is >=(2-(21/20)^2)/8=359/3200>1/9. The central face has area
excess at least the sum of its three edge gaps divided by 9.
Each exterior face across a triangle edge contributes that
edge gap divided by 8 by (2). These central and exterior faces
are all distinct across vertex-disjoint triangles: any face
sharing an edge with two of the disjoint triangles would
need four vertices, and a different face cannot share two
edges with one triangular face. Therefore for such a family F,

    sum_{e in the triangles F} (|e|^2-1)
          <= (72/17)c0 (g-h).                               (10)

All bounds are simultaneous necessary conditions for any
finite S, any lattice phase/orientation, and any saturated
completion of the corresponding periodic replacement. In
particular the integer g-h must be at least the ceiling of
the corresponding energy divided by its stated constant.
No new original optimizer is claimed.

## 3. Consequences for the original optimum

Let A be an original n-point global optimizer with diameter
D>=160 and let K be its convex hull. Averaging lattice phases
gives E |N(A)| = area(union of open unit disks at A)/c0.
This area is at most area(K)+perimeter(K)+pi by Steiner.
The usual isodiametric and perimeter bounds are
area(K)<=pi D^2/4 and perimeter(K)<=pi D.
Also n>=pi D^2/(4c0)+1: for each diameter d<D,
every translated unit triangular lattice restricted to a disk
of diameter d has <=n-1 sites by original optimality (a
one-separated competitor of >=n sites can be reduced to n,
then scaled to minimum distance one if necessary).
Average over phases and send d up to D.
Hence some phase has

    g <= (pi(D+1))/c0 - 1.                                   (11)

Combining (8) with (11), the sum of squared distance excesses
of any matching of original pairs with length <=1+8/D<=21/20
is at most 4 pi(D+1)-4c0. This uses true original optimality
for the bound on g. The analogous sum across the entire
disjoint almost-unit triangle family from the verified n/14
theorem is at most (72/17)(pi(D+1)-c0) by (10).

For the established matching with >n/19 edges in a
hypothetical original triangle-free optimum, all gaps
are positive. If their squared distances are rational with
denominators <=Q, (8) forces |M|/Q <= 4 pi(D+1)-4c0,
and (10) also controls total strain, including on the
other two sides of each almost-unit triangle. This is an
aggregate strain bound, not a uniform positive gap; it does
not exclude arbitrarily large denominators or arbitrarily
small real gaps. The prior per-edge denominator exclusion
may be stronger for uniformly bounded Q.

## 4. Scope and next obligation

The exact budget (6)-(10) applies to arbitrary finite
replacements without the previous lattice cage boundary.
In particular it supplies a deficit-controlled saturated
periodic triangulation with few long edges, independent of
the size of the surrounding lattice period. It does not
imply that saturation points are original points, that
displacements relative to lattice labels are small, or that
any original gap vanishes. A further task is to use the
unchanged exterior lattice as a Dirichlet boundary to convert
the global edge energy into a displacement/defect estimate,
or use the integer energy costs of independent spatial
replacements to exceed the actual residual diameter cover.

Written proof only; external standard planar/periodic
Delaunay geometry, convex Steiner and isodiametric facts.
No formal kernel verification or unrestricted Erdős 99 claim.
