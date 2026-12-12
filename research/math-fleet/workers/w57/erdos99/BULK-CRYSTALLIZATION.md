# Bulk crystallization from periodic Delaunay energy

2026-12-12. Written continuation of PERIODIC-EDGE-ENERGY.md at
59eb10ff238452f6ed34de39a59dd832aed7d2ad. No kernel acceptance claimed.
Uses its periodic saturated completion and total squared-edge excess estimate.
The theorem is about original coordinates, but is approximate, not exact.

## 1. Setup and removal of nonoriginal sites

Let A be any original n-point global diameter optimizer, K its convex hull,
D its diameter, and c0=sqrt(3)/2. Assume D>=160. By the disk/lattice averaging
argument in PERIODIC-EDGE-ENERGY, n>=pi D^2/(4c0)+1. Choose a lattice phase
with g=|N(A)|-n <= pi(D+1)/c0-1. Periodize the finite replacement and
saturate, adding h<=g sites per period. Take the periodic Delaunay
triangulation of the resulting packing P. Choose the period large enough
that K+B(0,10D+100) is embedded without meeting other copies of A.
All distances in this neighborhood are ordinary planar distances.
Every edge has length <2, all faces have circumradius <1, and

    E_total = sum_e (|e|^2-1) <= 45 c0(g-h) <= 45 pi(D+1).

All sums in this neighborhood count distinct edge orbits provided the
period is large as above. The number of nonoriginal P sites in K is O(D),
with an absolute implied constant. Here is an elementary verification
without needing Oler. Write L for the chosen unit lattice. Its Voronoi
cells have area c0 and radius <1. Thus |L intersect K| <=
(area K + perimeter K + pi)/c0. The cells of N(A) outside K lie in
(K+B(0,2)) minus the inner erosion K_{-1} (up to null boundaries).
The area of the inner strip of width 1 is <= perimeter K, by the coarea
formula for distance to the boundary and monotonicity of convex perimeter;
this holds even if the erosion is empty. Hence
|N(A) outside K| <= (3 perimeter K+4pi)/c0.
The number of retained lattice sites in K is exactly
|L intersect K| - n - g + |N(A) outside K|, bounded by
(4 perimeter K+5pi)/c0 using the lower bound on n and isodiametry.
The h added sites contribute O(D) more. Every original site is still in P.

For a one-separated set, the number of points in a ball of radius s
is at most (2s+1)^2 by disjoint radius-1/2 disks. The count of original
points within distance s>=1 of the hull boundary is O(D s+s^2),
by the same disks and the outer and inner convex boundary strip
area estimates. These bounds apply uniformly in A.

## 2. Local energy implies an original-coordinate lattice chart

Let integer R>=4, 0<epsilon<=1/10, and x in A. Suppose every P site
in B(x,4R+10) is original and the sum E_x of squared edge excesses
over edges with both endpoints in that ball is at most

    epsilon / (100(R+1)).

Then there is a translated and rotated unit triangular lattice, with
basis u,v at 60 degrees and origin x, and an injective map

    f: {(i,j) in Z^2: |i|+|j|<=R} -> A

such that f(0,0)=x, |f(i,j)-(x+i*u+j*v)| <= epsilon,
and the induced periodic Delaunay edges on these images are exactly the
nearest-neighbor lattice edges. Furthermore every original site in
B(x,R/4) is among these images.

Proof. Put e_ab=|a-b|^2-1>=0. In any triangle with all three gaps
summed to s<=1/100, its angle theta at any vertex differs from pi/3
by at most 4s. Indeed for squared adjacent sides a,b and opposite c,
cos(theta)=(a+b-c)/(2 sqrt(ab)); sqrt(ab)-1 <= ((a-1)+(b-1))/2,
and |cos(theta)-1/2|<=s. The intermediate cosine interval is contained
in [0.49,0.51], so the derivative of arccos has absolute value <2.
The weaker coefficient 4 suffices.

Every vertex within distance 2R+2 of x has its entire incident face
star in the local ball, because edges have length <2. All its face
angles differ from pi/3 by at most 4E_x<=0.004. Their cyclic sum is
2pi, so exactly six faces/edges occur. Use any first edge at x
to orient the lattice frame (direction, not length). At every
subsequent vertex, transport the frame by identifying the reverse
incoming edge with the reverse ideal step, and identify the six
outgoing slots in cyclic order. Turning from the reverse incoming
edge to another slot introduces angular error at most four times
the sum of all face edge gaps in that vertex star (each triangle
angle error is bounded as above; full cyclic turns are unnecessary).

Along a path whose vertices prior to its last step are distinct,
the sum of star-face gap sums is at most 6 E_x: each edge has two
incident faces, each of which can be counted at its three vertices.
Hence the cumulative angular error of every step is at most
24 E_x. At x use the same cyclic angle bound starting from the
chosen reference edge. The same total bound includes that initial
star. Every step has length in [1,2), and its length error is at
most half its squared gap. The vector error of each step from its
specified ideal lattice step is <= 24 E_x + e_step/2, using the
unit direction difference bounded by the angle difference.

For each (i,j), follow a canonical ideal path of |i| signed u steps
then |j| signed v steps. It is monotone in projection onto the
bisector of the two chosen signed directions: their mutual angle
is at most 120 degrees, so each ideal step has projection >=1/2.
When only one direction occurs use that direction. Inductively the
actual path is simple: as long as all prior vertices are distinct
the above angle bound applies, each actual step has strictly
positive projection (24 E_x<1/4), and cannot revisit a vertex.
All traveled vertices and their stars are in the local ball by the
length <2 bound, including a possible extra step. For a canonical
path followed by one extra arbitrary nearest-neighbor lattice
step, the preceding vertices are still distinct; the last may
repeat a vertex without affecting the estimate.

The sum of vector errors for any such path of length <=R+1 is
<=24(R+1)E_x+E_x/2 < epsilon (the steps are distinct edges
except that the last could repeat one; even using E_x rather than
E_x/2 as the second term suffices). This proves the position
estimate and defines f by canonical paths. Different ideal labels
are separated by >=1, so their images differ as 2epsilon<1.
If two labels are nearest neighbors, append the corresponding
one step to the canonical path to the first. Its endpoint and the
canonical image of the second are at distance <=2epsilon<1,
hence coincide by one-separation. This proves the required
adjacency. Any non-nearest pair of labels is at distance >=sqrt(3);
its image distance is >=sqrt(3)-2epsilon>1.05, so cannot be a
Delaunay edge in the local ball (all local squared gaps <=E_x).
This proves the induced graph assertion.

Finally every y in B(x,R/4) is within 1/sqrt(3) of an ideal
lattice label. The label's Euclidean norm relative to x is <=R/4+1/sqrt(3).
For the 60-degree basis, |i|+|j| <= 2|i*u+j*v|, by Cauchy-Schwarz
or the two sign cases. Thus |i|+|j| <=R/2+2/sqrt(3)<=R for R>=4.
The corresponding original image is within 1/sqrt(3)+epsilon<1
of y. If y is an original site, it equals that image. QED.

## 3. Most original sites have growing lattice charts

For any R>=4 with 4R+10<=D, the count of original centers failing the
hypotheses in section 2 is

    O(D R + R^2) + O(D R^2) + O(D R^3/epsilon)
      = O(D R^3/epsilon).

Indeed exclude the boundary strip of width 4R+10 and every center
within that radius of any of the O(D) nonoriginal sites inside K.
For remaining centers, double-count local energies: each periodic
edge can be counted only for centers within 4R+10 of its first
endpoint (choosing its embedded representative in the neighborhood
of A). There are O(R^2) such centers by disjoint disks. Thus
sum_x E_x <= O(R^2) E_total <= O(D R^2). Markov at the threshold
epsilon/(100(R+1)) proves the last term. All constants absolute.

Since n=Omega(D^2), for ANY R(D)->infinity and epsilon(D)->0
with R^3/(D epsilon)->0, a fraction 1-o(1) of the ORIGINAL sites
have the original-coordinate charts above. Example:
R=floor(D^(1/4)), epsilon=D^(-1/8) (eventually R>=4 and epsilon<=1/10).
More generally any exponent for R strictly below 1/3 works with
a sufficiently slowly vanishing epsilon.

This controls bulk patch geometry on a diverging scale without
assuming a preexisting lattice cage, consistent contact labels,
a fixed global grain count, or a uniform positive gap on nonunit
edges. It does NOT control the common orientation of different charts,
does not show any distance is exactly one, and excludes a boundary
strip which may contain every diameter terminal. No claim of an
exact triangle, global single-lattice approximation, or new optimizer.
The actual next gap is transmission of this local bulk coherence to
the diameter boundary or a strict shortening exchange. Written
argument only, based on the prior written periodic energy theorem.
