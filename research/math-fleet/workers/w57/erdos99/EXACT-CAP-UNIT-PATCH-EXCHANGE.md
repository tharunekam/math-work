# Exact circular-cap boundary cost for original unit-face replacement

2026-12-11 UTC, w57 generation 3. Written mathematics, not independently reviewed or Lean-verified. Strengthens SHALLOW-COLLAR-UNIT-PATCH-EXCHANGE.md (23b5b73dcc2543a45dc4c4a466fb9108f3903915) by using the exact forbidden cap instead of a uniform inner collar. It applies to nonconvex patches, holes and multiple components as well as convex polygons. It uses genuine global optimality at the original cardinality, and does not assume the original core is globally optimal at its own cardinality.

## 1. Exact single-edge shielding

Use coordinates a=(0,0), b=(1,0) for an original unit edge. Put delta=sqrt(3)/2. Suppose x=(s,-h), h>=0, is an original site other than a,b and has distances >=1 from both endpoints. Suppose p=(t,z), z>=0, is on the other side of the edge and the segment xp crosses [a,b]. If |x-p|<1, then both s and t are strictly between 0 and 1. To prove this, if s<=0, the crossing implies t>=0; then |x-p|^2=(t-s)^2+(z+h)^2>=s^2+h^2>=1. If s>=1, use b and t<=1 instead. If t<=0 and s>=0, use a with the same inequality; if t>=1 and s<=1, use b. If both are on the same side of the interval, a crossing is impossible unless at the common endpoint, and such a crossing already implies |x-p|>=1. These statements also cover h=0 or z=0, though in the patch application both are strictly positive at a transverse crossing.

For 0<=s<=1/2, endpoint separation gives h^2>=1-s^2 and h>=delta. Expand:
    |x-p|^2 = (s-t)^2+h^2+2hz+z^2
             >= 1+t^2-2st+2delta*z+z^2
             >= 1+t^2-t+2delta*z+z^2
              = (t-1/2)^2+(z+delta)^2.
For 1/2<=s<=1 the same argument after reflecting t,s about 1/2 proves the identical conclusion. Thus every conflict across this unit edge lies in the open circular cap
    C_ab = {(t,z): z>=0, (t-1/2)^2+(z+delta)^2<1}.
The cap automatically has 0<t<1, and its area is
    sigma = integral_0^1 (sqrt(1-(t-1/2)^2)-delta) dt
          = pi/6 - sqrt(3)/4.
For a single edge this is sharp without triangle-freeness: the possible exterior site (1/2,-delta) realizes exactly this conflict cap. In a triangle-free A at least one endpoint separation of x is strict. In fact equality in the lower estimate at a cap-boundary point with z>0 and 0<t<1 would require s=1/2 and h=delta, an exact original unit triangle. This strictness is not needed below.

## 2. Global exchange with exact cap cost

Let R be a nonempty union of closures of selected bounded polygonal faces of an original unit-contact graph on a subset of A, as in SHALLOW-COLLAR. Let P count its distinct boundary unit edges and S=A intersect R. Each relative interior boundary edge has one locally inward side. Remove from int R the inward cap C_ab for each boundary edge (reflect coordinates if necessary), obtaining U.

Every x in A minus S and p in U satisfy |x-p|>=1. Otherwise follow the segment from x into R toward p and select its LAST boundary intersection y (finitely many polygonal segments, and p interior). If y is an original boundary vertex then |x-p|>=|x-y|>=1, contradiction. If the line runs along a boundary edge, its exit from that edge is a boundary vertex unless p is on the boundary, also impossible. Thus y is in the relative interior of a boundary edge and the crossing is transverse, with the segment locally entering the inward side. The straight line puts x and p in opposite supporting half-planes of this edge. The single-edge inequality proves that p is in the removed cap, contradiction. This argument remains valid even if x lies on the inward side of other edges, so no convexity assumption is used.

By area subadditivity,
    area(U) >= area(R) - sigma P.
For a global optimizer of diameter D>1, let tau be the minimum vertex cover size of the original diameter graph on A minus S. As in SHALLOW-COLLAR, a one-separated packing of |S|+tau points in U would replace S and that cover, giving n points with strictly smaller diameter (all inserted points in int conv(A)). Thus the maximum count q in U is <=|S|+tau-1. Triangular-lattice translation averaging gives delta*q>=area(U), whence
    area(R) <= delta*(|S|+tau-1) + sigma P.        (1)
When area(U)>0 the strict averaging lemma in FACE-LATTICE-DISCREPANCY-EXCHANGE.md improves (1) to strict inequality. Its finite-carrier hypothesis holds because the region boundary lies in finitely many polygonal edge lines and cap circles. The constant sigma is approximately 0.090586, versus 2+pi for the earlier full unit erosion, and versus r+pi*r^2 approximately 0.190 for the shallow-collar bound. This comparison is valid for ANY original A with the stated unit-face union and global optimality, not just triangle-free A.

## 3. Clean-grid and full-core consequences

For a clean m by k rhombus patch of distinct original sites, all its original points are the (m+1)(k+1) corners, P=2(m+k), and area(R)=sum sin(pi/3+e_ij), where e_ij is acute-angle excess in a triangle-free A. The strict form of (1) applies because area(R)>=delta*m*k and delta*m*k>2*sigma*(m+k) for m,k>=1 (since m+k<=2mk and delta>4sigma). Its exact cancellation delta+2sigma=pi/3 yields
    sum_ij (sin(pi/3+e_ij)-delta) < (pi/3)*(m+k) + delta*tau.       (2)
This improves the previous rectangle coefficient 1.249 (and the convex coefficient 2-delta) to exactly pi/3. For a macroscopic rectangular family it is a linear budget in D even when its cells have varying directions. Concavity converts it to an angular-excess bound as before. It cannot exclude grids with arbitrarily small positive excess.

For all bounded rhombi of the minimal full-cardinality core, retain the notation h,R4,b,E,f of SHALLOW-COLLAR. The same Euler substitution gives the non-strict necessary inequality
    sum_F (sin(pi/3+e_F)-delta)
        <= delta*((b+E)/2+f+tau)+sigma*(b+4f+E).
It is strict if the eligible area is positive, in particular when R4 is quadratic in D and the prior linear face budget holds. This is a direct improvement to the total original rhombic angular-defect budget.

## 4. Scope

No site of the surviving original optimizer has moved in this exchange. A strict improvement follows only if a count or area budget is violated; no proof of such a violation in every triangle-free optimizer is supplied. In particular, the previous matching may lie off core, and its narrow threshold gives upper, not positive lower, bounds on individual nonunit gaps. The full exact universal Erdős 99 statement remains open. This note is not a native proof or a submission candidate.
