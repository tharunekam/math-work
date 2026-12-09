# Finite missing-component exchange and one-third exact phase ceiling

2026-12-09 UTC; w57 generation 2; run w57-erdos99-20261205. Written mathematics, not Lean-verified or independently reviewed. Builds on the face injection in MIXED-SITE-FACE-INJECTION.md and the saturation/Delaunay method of SATURATED-DELAUNAY-CAGES.md, but no polygon boundary or original triangulation is required. The exchange below applies directly to the ORIGINAL optimizer.

## Theorem

Let A be a finite one-separated n-point diameter minimizer, D>1, Lambda any unit triangular lattice phase, B=A intersect Lambda, m=|B|. Use the six-neighbor unit-edge graph of Lambda. Let C range over the finite connected components of Lambda minus B. For each a in A minus B choose any elementary closed lattice triangle T(a) containing a; its vertices are missing (and in the same missing component). Let A_C be the original off-lattice sites assigned to C by this rule. Let tau be the minimum vertex-cover size of the original diameter graph.

Then for every finite missing component C, |C|-|A_C| >= 1, and

    sum_{C finite} (|C|-|A_C|) <= tau-1.                         (1)

In particular there are at most tau-1 finite missing components. This holds even without triangle-freeness. If A is triangle-free, let e be the number of unit edges in B, c the number of connected components of the graph B (0 if B empty). Then

    e-m+c <= tau-1.                                              (2)

Let R be all vertices of elementary lattice faces meeting conv(A), N=|R|. The previous face-injection bounds and (2) imply

    3m+n+2c <= 2N+2(tau-1).                                      (3)

Consequently every exact single phase in a triangle-free original optimizer satisfies m <= n/3+O(sqrt(n)), uniformly in phase. This strengthens 5/13 from OPEN-DISK-FACE-CAPACITY.md. The structural cycle-rank bound (2) may be useful independently of occupancy.

## 1. Blockers cannot cross missing components

Every a off Lambda is strictly less than one from all three vertices of its chosen T(a), by strict convexity of squared distance on the unit equilateral triangle. Thus all three are missing and mutually adjacent. No two off-lattice sites can be assigned the same elementary triangle since its nonvertex points have pairwise distance <1.

A key additional fact is that every lattice site x with |a-x|<1 belongs to the SAME missing component as T(a). Indeed among the vertices v of T(a) at least one has |a-v|<=1/sqrt(3) (the covering radius of the triangular lattice, or the elementary nearest-corner partition of an equilateral triangle). Consequently |x-v|<1+1/sqrt(3)<sqrt(3). Lattice distances strictly below sqrt(3) are only 0 and 1: squared lattice norms are i^2+ij+j^2, never 2 (modulo 3 they are 0 or 1). The site x is missing by original separation and hence is v or its missing unit neighbor. This also shows that the assigned component does not depend on which containing triangle was chosen on a shared edge.

It follows both that every blocker of any x in C is in A_C and that

    X_C = (Lambda minus C) union A_C

is a one-separated infinite packing. It agrees with Lambda outside a bounded region if C is finite. This auxiliary packing is NOT itself an original optimizer.

## 2. Finite-perturbation crystallization (independent saturation proof)

Suppose X is any one-separated infinite planar packing obtained by removing finitely many sites of Lambda and inserting finitely many other sites. Write r for the number removed, s for the number inserted outside Lambda (cancel any unchanged sites first). Then r>=s, with equality only if X=Lambda.

To prove this, greedily add sites one at a time wherever their separation from the existing packing is >=1. Every possible addition is in a fixed bounded region: a nearest lattice site lies at distance <=1/sqrt(3), so it must belong to the finite deleted set. Disjoint radius-1/2 disks bound the number of additions. The process terminates with a saturated locally finite packing Y, differing from Lambda only in a bounded region. Let k be the number added. Every point of the plane is strictly less than 1 from some Y-site. Its Voronoi cells are compact polygons, and the planar Delaunay cellulation, triangulated consistently in each cocircular face, has all triangle circumradii R_T<1 and side lengths >=1. These are the same classical Voronoi-Delaunay existence facts used in SATURATED-DELAUNAY-CAGES.md.

Here is a short independent proof of the area inequality. The sine rule and each side >=1 give sin(angle)>=1/(2R_T)>1/2 at every angle. Each angle is therefore >pi/6. The largest angle lies in [pi/3,2pi/3), so its sine is >=sqrt(3)/2, with equality only at pi/3. The area from its two adjacent sides is at least a0=sqrt(3)/4, and equality forces all angles pi/3 and all sides 1.

Choose a large regular lattice hexagon Q strictly containing the entire finite perturbation and all added sites. Subdivide its boundary into unit lattice edges. All these edges belong to every Delaunay triangulation of Y: their closed diameter disks contain no third Y-site by one separation (the two squared distances to the edge endpoints would sum to <=1). The triangles inside Q therefore triangulate the disk with all Y-sites in Q. If b is its number of boundary lattice sites, J_L its lattice interior count and J the Y interior count, Pick's theorem and Euler's disk formula give area(Q)=a0(2J_L+b-2), while the number of Delaunay triangles is 2J+b-2. Thus

    r-s = k + (2/sqrt(3)) sum_{T inside Q}(area(T)-a0) >= 0.

If r=s, k=0 and all triangles are unit equilateral. Starting at a boundary unit lattice edge and propagating across the connected triangle dual, every triangle vertex belongs to Lambda. Equal site count then implies Y intersect Q = Lambda intersect Q, so X=Lambda globally.

Apply this to X_C. Since C is nonempty, and all A_C are off-lattice, X_C is not Lambda. Thus |C|-|A_C| is a strictly positive integer. This avoids the need to construct a simple occupied boundary cycle for a missing component, which might have holes or pinches.

## 3. Simultaneous exchange and true fixed-cardinality optimality

Every x in a finite C lies strictly inside conv(B). Along each of the two opposite rays in a lattice direction through x, the first site leaving C belongs to B; otherwise the missing unit-edge path would extend C. Apply this in two nonparallel directions. The four occupied endpoints have x in the interior of their convex hull (the two line segments cross at interior points).

There are only finitely many finite missing components, since they lie in the bounded conv(B). For all of them simultaneously, remove A_C and insert C. Section 1 proves that no retained off-lattice site is closer than 1 to any insertion; lattice sites are mutually one-separated. All insertions lie in int(conv(A)). Their distances to any point of conv(A), including other insertions, are strictly less than D: moving a hull-interior endpoint a small amount directly away from the other endpoint stays in the hull and increases distance. All retained original pairs of distance D are covered by a minimum original diameter-graph vertex cover. If the sum of surpluses is >=tau, deleting that cover (or its retained part) leaves at least n one-separated sites, with every pair distance <D. Retain n and rescale down if necessary for exact minimum separation 1. This contradicts original global optimality and proves (1).

## 4. Unit graph cycle-rank obstruction

Draw the induced unit lattice graph on B. It is planar (subgraph of the regular triangular tessellation). It has e-m+c bounded complementary faces by Euler, including when disconnected. If A is triangle-free, every bounded face contains a missing lattice vertex. To see this, take a point in the open face off the lattice skeleton, in the interior of a unique elementary triangle. The triangle interior lies entirely in the same face since drawn graph edges are tessellation edges. Not all three vertices of the triangle can lie in B, by triangle-freeness. A missing vertex x is not on any drawn edge and can be joined to the interior point in the complement, hence lies in that bounded face. Its entire missing connected component lies in that face: missing unit edges never cross occupied unit edges nor touch occupied vertices. It is therefore finite. Different bounded faces contain distinct finite missing components. Equation (1) gives (2).

This proves the exact original graph-cycle constraint even if many disjoint B components and holes are present. A point-free complementary face that is itself an elementary triangle would contradict the triangle-free hypothesis.

## 5. One-third occupancy

In the notation of MIXED-SITE-FACE-INJECTION.md, F_i counts elementary faces wholly in R with i vertices in B. The off-lattice face injection gives F_0>=n-m, F_3=0, and counting all faces gives

    6m=F_1+2F_2,
    F_0+F_1+F_2<=2N,
    F_2>=5m+n-2N.

Every occupied unit edge belongs to two elementary faces, both in R, and both have exactly two occupied vertices (triangle-freeness); conversely each F_2 face contributes its unique occupied edge. Hence F_2=2e. By (2), F_2<=2m-2c+2(tau-1). Combining proves (3). The previously established uniform N<=n+O(sqrt(n)) and tau=O(sqrt(n)) (lattice count by isodiametry/translated-lattice competitor and hull-perimeter bound) now give m<=n/3+O(sqrt(n)).

## Scope and next gap

The key novel fact is locality of blockers by missing components, coupled with finite-perturbation rigidity and a simultaneous original global exchange. It does not assume an original short-edge triangulation, a simple boundary polygon, or that the whole original packing lies on a lattice. It forces the original occupied phase graph to have only O(D) independent cycles, and forces an original exact unit triangle for phase occupancy > (1/3+eta)n for any fixed eta>0 and all sufficiently large n. It does not show sufficient exact phase occupancy or enough lattice-oriented cycles in arbitrary original optimizers. A near-unit matching alone supplies neither. No unrestricted root proof or new native acceptance is claimed; classical planar Delaunay/Pick/Euler facts and all geometric interfaces remain to be formalized. No submission to upstream.
