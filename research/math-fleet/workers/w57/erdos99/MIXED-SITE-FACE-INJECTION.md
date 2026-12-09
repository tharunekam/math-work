# Mixed-site face injection improves the exact lattice-phase occupancy ceiling

2026-12-09 UTC; w57 generation 2; w57-erdos99-20261205. Ordinary written mathematics, not Lean-compiled or independently reviewed. Builds on the exact safe-hole insertion lemma in LATTICE-HOLE-INSERTION-BUDGET.md but uses the OFF-lattice original points as additional incidence constraints.

## Statement

Let A be an original one-separated n-point global diameter minimizer, D>1, containing no exact unit equilateral triangle. Let Lambda be an arbitrary translate and rotation of the unit triangular lattice. Set B=A intersect Lambda, m=|B|, K=conv(A). Let R consist of all lattice vertices of closed elementary unit equilateral lattice faces meeting K, and N=|R|. Let h be the number of missing sites whose six cyclic neighbor directions have no two consecutive missing directions (safe holes). Let tau be a minimum vertex cover cardinality of the original diameter graph. Then

    34 m <= 28 N - 14 n + 12 h
         <= 28 N - 14 n + 12(tau-1).                    (1)

In particular, uniformly over all lattice phases and original triangle-free optimizers,

    m <= (7/17)n + O(sqrt(n)).                          (2)

This strengthens the earlier 7/13 asymptotic ceiling, with no assumption on the nonlattice sites. It does not force exact phase occupancy in arbitrary optimizers.

## Proof: independent geometric injection

All elementary lattice faces incident to a point of B are contained in R. For every off-lattice original point a in A minus B, choose any elementary closed face T(a) containing a. The point is not a lattice vertex. Its distance to EACH of the three vertices of T(a) is strictly less than 1: by convexity the closed face has diameter 1, and the equality cases for a distance from a fixed vertex are precisely the other two vertices (strict convexity of squared Euclidean norm on a nontrivial segment). Thus none of these three vertices belongs to B. The chosen face meets K and hence has all vertices in R.

Moreover two distinct nonvertex points in a closed unit equilateral face have distance strictly less than 1 (the same strict convexity argument on either point). Therefore T is injective on A minus B, since A is one-separated. This remains valid when a point lies on an elementary edge and either adjacent face is chosen.

Let F_i count elementary faces having all vertices in R and exactly i in B. Triangle-freeness gives F_3=0. The injection proves

    n-m <= F_0.                                        (3)

Counting the six faces incident to each B site, and bounding all face incidences at R vertices by six, gives

    6m = F_1+2F_2,   F_0+F_1+F_2 <= 2N.                (4)

## Independent cyclic incidence inequality

For a missing lattice vertex x in R minus B, let c(x) count cyclic adjacent pairs of occupied unit directions, z(x) count cyclic adjacent pairs of missing unit directions. Set H(x)=1 if z(x)=0 and H(x)=0 otherwise. Then

    5 c(x) + 3 z(x) <= 18 + 12 H(x).                     (5)

Proof: If all six directions are missing, the left side is 18. If z=0 then c<=6, so the left side is at most 30. Otherwise both colors occur, and at least two of six cyclic pairs are mixed, so c+z<=4. The occurrence of two consecutive missing directions kills at least three pairs, giving c<=3. Hence 5c+3z=2c+3(c+z)<=18. These exhaust the cases. This also was exhaustively checked for the 64 cyclic binary masks by Python; see the accompanying script.

Every safe hole lies in R, since it has an occupied neighbor and is a vertex of an elementary face incident to that neighbor. Each two-occupied face has exactly one missing vertex and is counted by c there; conversely all c-pairs at missing vertices in R produce faces wholly in R (both other vertices belong to B). Each all-missing face is counted by z at all three vertices, possibly with additional z-pairs leading outside R. Consequently

    F_2 = sum c(x),   3F_0 <= sum z(x),   h=sum H(x).

Summing (5) yields

    5F_2+9F_0 <= 18(N-m)+12h.                           (6)

Using (4) and (6),

    30m <= 10N + 5F_2 - 5F_0
        <= 28N - 18m - 14F_0 + 12h.

Now (3) gives 34m <= 28N-14n+12h, the first part of (1).

## Exact optimality and the asymptotic ceiling

For completeness the earlier safe-hole shielding proof is as follows. At each safe hole x, every direction is within 60 degrees of an occupied unit direction u. If an original site a had 0<|a-x|=t<1, then |a-(x+u)|^2 <= 1+t^2-t<1, contradicting one separation. No original site equals x by its definition. Every safe hole lies strictly in the interior of conv(B), since the occupied directions have no gap greater than 120 degrees. All safe holes can be inserted simultaneously (they are on the same lattice). Their distances to every site in K are strictly below D, since a hull-interior point cannot realize the diameter against any other hull point. If h>=tau, insert them and delete a minimum vertex cover of the original diameter graph; retain any n remaining sites. All remaining pair distances are strictly below D, while all separations are at least one. If necessary rescale down to achieve exact minimum one. This contradicts global optimality, so h<=tau-1. If B is empty the bound is already trivial (the same counting proof still works); if K is collinear there are no safe holes.

Every r in R is within distance one of K. The Voronoi cells at R have disjoint interiors, area sqrt(3)/2, and circumradius 1/sqrt(3). Their union has diameter at most D+2+2/sqrt(3). Isodiametry therefore gives N<=kappa(D+2+2/sqrt(3))^2, with kappa=pi/(2sqrt(3)). As in the earlier occupancy note, hull vertex count bounds tau<=pi D for noncollinear A, and tau=1 for collinear A. Averaging translated lattice counts in disks of diameter d<D gives kappa d^2<=n-1 by optimality (otherwise an n-point subset is a shorter competitor); let d tend to D. Thus N<=n+O(sqrt(n)), tau=O(sqrt(n)), with absolute constants. Substituting in (1) proves 34m<=14n+O(sqrt(n)), i.e. (2).

## Scope

For every fixed eta>0, sufficiently large original optimizers with at least (7/17+eta)n exact sites in any one unit triangular lattice phase must have an exact unit triangle. The argument genuinely uses original global optimality, not merely local saturation or a chosen replacement optimizer. Approximate membership cannot replace exact membership; the previous alternating-radius ring example remains an obstruction. The unrestricted root remains open. No upstream submission or native check claimed.
