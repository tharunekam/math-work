# Periodic-motif comparison with arbitrary convex defect islands

2026-12-11 UTC; w57, generation 3. Written mathematics only. This extends PERIODIC-MOTIF-DIAMETER-COMPARISON.md (commit 39111e5df98a2189da99290925ff5ae40865c766). The point is to replace the prior o(D) *number of exceptional sites* requirement by a perimeter budget, allowing arbitrarily many exceptional original sites within sparse compact islands. No exact-triangle or Lean acceptance claim.

## Statement

Let A be a finite planar one-separated set, K=conv(A), D=diam(A)>=4, P a one-separated periodic reference packing with period lattice L, covolume s, M distinct motif cosets and density rho=M/s<=rho_*:=2/sqrt(3) by Thue. Assume s<=(D+2eps)/4 and 0<=eps<=1/4. Let F be a centered half-open fundamental parallelogram for L, with |x|<=c for x in F (c can be the sum of the two generator lengths divided by 2). Let lambda be the shortest period length, h=s/lambda. Choose compact convex defect regions U_1,...,U_m of positive area contained in K, with pairwise disjoint interiors. Write V=sum area(U_j), L_U=sum perimeter(U_j). Suppose at most q original sites outside their union lack a representative in P within eps. The remaining sites inside the islands are completely unrestricted. Then, with d=D+2eps and an absolute C,

 n <= rho*pi*d^2/4 + (rho_*-rho)*V
      + C*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2))
      + (1/2+rho*(eps+c))*L_U + m + q.                (1)

In particular, subtracting the reference density deficit,

 n <= kappa*D^2 + 4*kappa*D*eps + 4*kappa*eps^2
      - (rho_*-rho)*(pi*D^2/4-V)
      + C*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2))
      + (1/2+rho*(eps+c))*L_U + m + q,                (2)

where kappa=pi/(2sqrt(3)).

## Proof

1. Put K_eps=K+B(0,eps). Its diameter is at most d. Let A_out be the original sites outside the closed union of the U_j, discarding the at most q exceptions. Choose a representative for each remaining site. These representatives are distinct: if two shared a representative, their separation would be <=2eps<=1/2. They belong to P intersect K_eps. They cannot lie in the open deep interior W_j={p in U_j: dist(p,R^2\U_j)>eps}, because then the entire closed eps disk at p is contained in U_j. The W_j are pairwise disjoint and are subsets of K_eps. Hence

 |A_out| <= |P intersect K_eps| - sum_j |P intersect W_j|.  (3)

Here A_out denotes only the nonexceptional outside sites. We do not assume a representative is an actual original site.

2. For one motif coset p_0+L, tile the plane by cells p+F centered at its sites p. The open core {x in U_j: dist(x,R^2\U_j)>eps+c} is covered by cells with centers in W_j: if x lies in p+F, then |p-x|<=c and the distance-to-complement function is 1-Lipschitz. Thus s*|(p_0+L) intersect W_j| is at least the area of that core. For any compact convex U of positive area and t>=0, the core has area >=area(U)-t*perimeter(U). One proof uses the coarea formula for the distance-to-complement inside U: it has gradient of norm one almost everywhere in the interior, and all positive inner parallel bodies are convex subsets of U, so their perimeters are <=perimeter(U) by Cauchy's projection formula. Integrating the perimeter upper bound to depth t gives the estimate even past extinction of the core. Boundary level sets at positive depths have planar area zero except possibly the final maximum level; that maximum set has empty interior for a bounded convex body, and also area zero. Summing over the M motif cosets gives

 |P intersect W_j| >= rho*(area(U_j)-(eps+c)*perimeter(U_j)). (4)

The RHS may be negative for tiny islands; this is harmless.

3. Assign each original site inside the union to a single containing island (including boundary points belonging to two islands). Oler's inequality applies to each assigned one-separated set in its compact convex region, yielding an upper bound rho_* area(U_j)+perimeter(U_j)/2+1. In the prior density-aware periodic count, equation (5) of PERIODIC-MOTIF-DIAMETER-COMPARISON.md, take Y=P intersect K_eps (finite, diameter <=d); that result gives

 |Y| <= rho*pi*d^2/4 + C*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2)).

Insert this and (4) into (3), add the assigned inside counts and q. This is (1). Since V<=area(K)<=pi*D^2/4, rho<=rho_*, and pi*d^2/4=pi*D^2/4+pi*D*eps+pi*eps^2, we obtain (2). No overlap of the eroded regions or double counting of original sites occurs.

## Global optimality corollaries

For an original optimizer, use the strict smaller-diameter competitor derived from Jeong's December 3, 2026 disk bound (Theorem 1, equation (8), https://hexagonmath.org/pdf/2612.00324v1, pp. 11-13): for D>400000, n>=1+kappa*D^2+gamma*D with gamma=73/10000 (take radii increasing to D/2 from below; at each radius a packing with n or more sites contradicts optimality, by selecting n sites and normalizing if needed). Therefore (2) implies

 1+gamma*D+(rho_*-rho)*(pi*D^2/4-V)
 <= 4*kappa*D*eps+4*kappa*eps^2
    + C*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2))
    + (1/2+rho*(eps+c))*L_U + m + q.                 (5)

If the reference has two independent periods of lengths <=H, then c<=H, s<=H^2 and h<=H. As in the prior comparison, if H=o(D^(1/4)), the periodic count error is o(D). Thus no unbounded sequence of original global optimizers can satisfy all of

 eps=o(1), H=o(D^(1/4)), H*L_U=o(D), m+q=o(D).        (6)

This is stronger than requiring only o(D) exceptional original sites, because no restriction at all is imposed on the population in the islands. For example, for bounded H a single disk of radius D^alpha (1/2<alpha<1) contained in K has permissible perimeter o(D) and may contain order D^(2alpha) arbitrary sites. The theorem does not assert such a disk or periodic approximation exists in an arbitrary optimizer.

A second consequence retains the nonnegative density-deficit term in (5). In any sequence where the RHS of (5) is O(D) and V<= (1-beta)*pi*D^2/4 for a fixed beta>0, rho_*-rho=O(1/D). If the RHS is o(D), the contradiction holds even for a changing reference density and any V. For a reference lattice (one motif), rho=1/s, so under the O(D) hypothesis s-delta=O(1/D), delta=sqrt(3)/2, because rho is bounded below away from zero for large D. For the unit-side rhombic lattice with Gram cross term 1/2-eta, 0<=eta<=1/2, its s=sqrt(3/4+eta-eta^2), so eta=O(1/D) follows from (s-delta)(s+delta)=eta(1-eta)>=eta/2. This is a necessary bound, not eta=0.

## Limitation and next obligation

Actual triangle-freeness and the verified original near-nonunit matching do not currently imply a single small-period approximation outside islands of sublinear weighted perimeter. In particular a macroscopic grain boundary can have perimeter comparable to D, so deleting a whole grain is not free. The result converts the earlier exceptional-count barrier into a geometric boundary-length barrier and permits large dense exceptional populations in compact islands; it does not solve Erdos99.erdos_99. Uses the prior written periodic count, standard Oler/Thue inequalities, convex coarea and Cauchy perimeter monotonicity, and the cited Jeong disk construction. No independent mathematical review or native Lean replay of this argument.
