# Fourier discrepancy from exposed periodic unit-contact boundary runs

2026-12-10 UTC, w57 generation 3. Written mathematics only, not independently reviewed or Lean-verified. Input: FACE-LATTICE-DISCREPANCY-EXCHANGE.md. This is a separate conditional face-capacity bound, designed for the regions obtained by excluding unit disks around the inherited original-coordinate skeleton. The boundary-pattern hypotheses are explicitly additional.

Let V be a bounded planar region with piecewise smooth exposed boundary (finite union of line and circle arcs, up to endpoints; use outward normal on each separating arc). Let q be its maximum one-separated count, delta=sqrt(3)/2, mu=area(V)/delta, rho=1/delta=2/sqrt(3).

Suppose its exposed boundary is the union, up to arc endpoints, of the following disjoint pieces:
* An aligned run of m consecutive complete unit-radius arcs, from consecutive unit-spaced centers on a straight line, with V consistently on the same side of the scalloped envelope. In coordinates with the centers on y=0 and V on the upper side, the jth arc is y=sqrt(1-(x-j)^2), j-1/2<=x<=j+1/2, after a common translation.
* Other runs indexed by j, each of m_j arcs that are consecutive translates of one such complete arc by a unit vector u_j, with the same outward normal field under translation. The starting arc and the choice of the side of the envelope may differ between runs.
* Remaining exposed boundary of total length P_rem.

These are exact boundary properties, not consequences of having many near-unit triangles. An exposed arc can only be counted once. Boundaries that are measure-zero slits with V on both sides are not exposed boundaries.

Choose the rotated triangular lattice with a shortest dual vector xi=rho*e normal to the aligned run (e is the upward direction above). Set
    H_j=min(m_j,1/|sin(pi*xi dot u_j)|)
when the sine is nonzero, and H_j=m_j otherwise. Then

    q-mu >= max(0,(5*m/6 - (pi/3)*sum_j H_j - P_rem)/(2*pi)).    (1)

Proof. Write F(x)=exp(-2*pi*i*xi dot x). The divergence theorem applied to e F gives
    a_V(xi) = -1/(2*pi*i*rho*delta) integral_boundary (e dot nu) F ds,
where nu is outward. Thus |a_V(xi)| is the modulus of the flux integral divided by 2*pi. The formula holds by adding Green's formula on the finitely many open cells of the carrier arrangement: shared interior interfaces cancel and isolated points and arcs with V on both sides contribute no flux.

For the aligned run, (e dot nu)ds=-dx. All points on the run have height between sqrt(3)/2 and 1 (plus the same translation), so their phases lie in an arc of width 2*pi*(rho-1). Multiply the entire aligned contribution by a fixed unit phase and a minus sign. Its real part is then >=m*cos(pi*(rho-1)) > 5*m/6. To verify the constant, rho<7/6 and pi^2<10 imply cos(pi*(rho-1)) >=1-(pi*(rho-1))^2/2 >1-10/72 >5/6. The integral is over total horizontal length m. There is no error growing with the number of scallops.

For each other run let C_j be the flux of its starting arc. Its length is pi/3, so |C_j|<=pi/3. Translation multiplies its flux by z_j=exp(-2*pi*i*xi dot u_j). The full run flux is C_j sum_(h=0)^(m_j-1) z_j^h, of modulus at most (pi/3)*H_j by the geometric series formula and the triangle inequality (including the resonant case z_j=1). The remaining flux has modulus <=P_rem. The reverse triangle inequality now bounds |a_V(xi)| below by the expression in (1) before the positive part. Finally q-mu>=|a_V(xi)| by nonnegative deficit periodization, and q>=mu. This proves (1).

## Consequence for the original face-exchange test

For an eligible region V_F=F intersect int(conv(A)) minus the open unit disks around inherited skeleton sites, if its exposed boundary admits this decomposition, define b_F to be the right side of (1). Then q_F>=ceil(mu_F+b_F). The prior independent face argument forces sum_F max(0,ceil(mu_F+b_F)-f_F)<=tau-1 over any family of such faces, with f_F the ORIGINAL off-core count and tau the full original diameter-cover number.

For example, if all the other run directions obey |sin(pi*xi dot u_j)|>=sigma>0, and there are J such runs, one can use the simpler lower bound max(0,(5*m/6 - pi*J/(3*sigma)-P_rem)/(2*pi)). Thus an aligned run that dominates the competing resonant and residual flux gives linear discrepancy. This is not a uniform bound for arbitrary faces: parallel or near-resonant opposing runs may cancel, other unit disks can clip the arcs, and the inherited face geometry has not been shown to provide such a dominant run. In particular the macroscopic matching estimate does not prove these hypotheses. The new inequality gives a computable conditional strict diameter-shortening certificate; the unrestricted exact original unit-triangle theorem remains open.
