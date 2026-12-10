# Original Delaunay strain budget from global insertion and paired-face exclusion

2026-12-10 UTC, w57 generation 3. Written mathematics only, not Lean-verified or independently reviewed. This directly concerns an ORIGINAL global optimizer, with no cage boundary, saturation, lattice alignment or contact-minimal replacement hypothesis.

Let A be a one-separated n-point global diameter minimizer, D>=160, K=conv(A), C an original diameter-graph vertex cover, c=|C|. Take any planar Delaunay triangulation of A (triangulate cocircular cells by noncrossing diagonals, and include all hull-boundary sites). K is nondegenerate by n>=pi D^2/(2 sqrt(3)) from triangular lattice averaging in disks of diameter strictly below D. Denote the number of hull boundary vertices by b, including collinear sites; then b<=P(K)<=pi D. Each face has an open empty circumdisk. Let a0=sqrt(3)/4.

## 1. Only O(D+c) original faces can have circumradius >=1

Call a triangular face bad if its circumradius R>=1. For each vertex p of any bad face with distance to the boundary of K >1, take its circumcenter z and put y=p+(z-p)/R. Then |y-p|=1, and |y-z|=R-1. The open unit disk centered at y is contained in the open empty circumdisk: |x-y|<1 implies |x-z|<R. Thus y is at distance >=1 from ALL original sites, and belongs to int(K). This witness is local even when the circumcenter is very far outside K.

Collect one witness for each such vertex (choose any incident bad face). Take a maximal one-separated subfamily X of the finite witness locations. If |X|>=c, delete C and insert c of these locations. Every inserted point belongs to int(K), so has distance strictly less than D to every point of K; all retained pairs have distance strictly less than D because C covers the diameter graph. Cardinality and separation are preserved, contradicting genuine global optimality (if necessary rescale down to minimum distance one). Hence |X|<=c-1.

Every deep vertex of a bad face lies within distance <2 of some x in X. For each x, such original vertices are at distance in [1,2) from x, so their disjoint open half-unit disks fit in an annulus of area strictly below 6*pi; at most 23 vertices per x. All other bad-face vertices are within distance one of boundary(K). Their half-unit disks lie in the radius-3/2 neighborhood of the polygonal boundary, of area <=3 P(K)+9*pi/4 (start with one disk and adjoin each boundary segment capsule, adding at most twice the radius times the segment length). At most 12D+9 vertices there. Thus all bad faces use at most

    V_bad <= 12D+9+23(c-1)

vertices in total. The induced planar subgraph has at most 3 V_bad edges, each incident to at most two bad faces; three edges per face give

    B := # bad faces <= 2 V_bad.

This bound concerns the original triangulation itself, not a saturated extension.

## 2. Total nonnegative area excess for good faces

Every good face has R<1 and all sides >=1, hence area >=a0. To see this, if its longest side >sqrt(3), use area=abc/(4R)>a0 (here a,b,c denote side lengths only). Otherwise put x=a^2-1, y=b^2-1, z=c^2-1, all in [0,2]. Heron's identity gives

    16 area^2 = 3 + 2(x+y+z) + 2(xy+xz+yz) - (x^2+y^2+z^2) >= 3.

The triangulation has 2n-2-b faces by Euler's formula. Write E=sum_good(area-a0). The isodiametric inequality and population lower bound give area(K)<=pi D^2/4<=2 a0 n. Bad faces have nonnegative area, so

    0 <= E <= a0(b+2+B).

All estimates are uniform in the chosen Delaunay diagonals.

## 3. Adjacent low-area long faces are impossible

A good face with area <9/20 and a side of length d>=3/2 has an obtuse angle opposite that side. Indeed write its endpoints as (-d/2,0),(d/2,0) and its third vertex as (x,h) with h>0. R<1 implies every side <=2, and h=2 area/d<3/5. One-separation from the endpoints gives |x +/- d/2|>4/5. If |x|>=d/2, the horizontal displacement to the farther endpoint exceeds d+4/5>=23/10>2, impossible. Hence |x|<d/2-4/5<=1/5. The two vectors from the apex to the endpoints have scalar product

    x^2+h^2-d^2/4 < 1/25+9/25-9/16 < 0.

Thus the opposite angle is obtuse. In a Delaunay triangulation the opposite angles of the two faces incident to any interior edge sum to at most pi (the empty circumcircle criterion, equality allowed for cocircular faces). Two good low-area faces sharing a side of length >=3/2 are therefore impossible.

Call a good face high if its area is >=9/20. Since 9/20-a0>1/100, their number H satisfies H<=100 E. Call a good face long if some side >=3/2. Every low-area long face can choose one such side; either it is a hull edge, or its neighboring face must be bad or high. A hull edge meets only one face and a bad/high face has only three edges. Consequently the number L of all good long faces satisfies

    L <= b+3B+4H <= b+3B+400E.

In particular all but O(D+c) original faces have all sides <3/2 and R<1. This eliminates the near-(1,1,sqrt(3)) low-area branch of Heron's inequality except for O(D+c) original faces, using Delaunay adjacency rather than a lattice-phase assumption.

## 4. Linear strain bound and original near edges

For any remaining good short face, x,y,z as above belong to [0,5/4]. Heron's identity now gives

    16(area^2-a0^2) >= (3/4)(x+y+z).

Its area is <=9/8, so area+a0<2. Therefore

    (a^2-1)+(b^2-1)+(c^2-1) <= 50(area-a0).

Summing, all incidences of side strain over the good short faces cost at most 50E. Delete the exceptional original vertices belonging to any bad or long face; at most 3(B+L) vertices are removed. Every remaining original Delaunay edge is incident to at least one good short face, and the total squared-length excess of all such distinct edges is <=50E.

In fact every original pair of length <=21/20 is a strictly Gabriel edge: any third site in the closed diameter disk would have the sum of its squared distances to the pair <=(21/20)^2<2, impossible. Such an edge occurs in every Delaunay triangulation because the diameter midpoint is strictly closer to its endpoints than to any other site. Edges with no incident good short face number at most 3(B+L), regardless of length. Thus for ANY original matching M of near edges of lengths s_e in [1,21/20],

    sum_{e in M}(s_e^2-1) <= 50E+3(B+L)*((21/20)^2-1).

In particular for a minimum diameter cover c=O(D), the right side is O(D) with absolute constants. For every fixed epsilon>0 at most O(D/epsilon) original near edges can have squared-length excess >=epsilon. This is a direct original-face strain budget independent of the earlier disk-overlap estimate, and pairs near the obtuse zero-excess branch with a neighboring area or insertion cost. It cannot contradict the already known positive-density matching with excess merely positive and O(1/D), whose total strain may itself be O(D) or smaller.

## 5. Scope and next gap

All ingredients are ordinary planar geometry, standard Voronoi/Delaunay duality, Euler and isodiametric inequalities and the earlier global lattice-averaging population bound. No new Lean/native verification or independent review is claimed. The global optimality step uses actual same-cardinality strict diameter shortening and never infers an original exact triangle from one appearing in a replacement. Next: convert the linear strain budget into many disjoint integer-surplus interior replacements, or prove that every triangle-free near-equilateral patch has a strictly positive quantized cost. Arbitrarily small positive strains remain possible locally; the unrestricted root is open.
