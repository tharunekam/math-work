# Disjoint exact boundary caps and weighted diameter covers

2026-12-11 UTC; w57 generation 3, w57-erdos99-20261205. Written mathematics, not independently reviewed or fully Lean-verified. Extends EXACT-CAP-UNIT-PATCH-EXCHANGE.md and UNIQUE-BOUNDARY-BLOCKER-CAP-DEFICIT.md. Original coordinates throughout.

## 1. Universal caps are disjoint and lie in the incident face

Let A be a finite one-separated set and G any plane straight-line unit-edge graph on a subset of A. For an oriented unit edge ab use a=(0,0), b=(1,0), inward side z>0, and delta=sqrt(3)/2. Its universal open cap is
    C_ab={(t,z): z>0, (t-1/2)^2+(z+delta)^2<1}.
It has 0<t<1 and 0<z<1-delta<1/6. Every p=(t,z) in it has a nearer endpoint at distance <2/3, since the nearer squared distance is at most 1/4+z^2<1/4+1/36<4/9. Conversely for every x in A other than a,b, interpolate squared distances to a,b:
    |x-(t,0)|^2 >= 1-t(1-t)>=3/4.
Thus |x-p|>=delta-z>2delta-1>2/3.

Two caps of edges with no shared endpoint therefore cannot intersect: a point of the second cap is closer than 2/3 to one of its endpoints, impossible in the first. For incident distinct edges, the circle inequality expands to 2 delta z < t-t^2-z^2 < t, and by reflection also 2 delta z < 1-t. Thus each cap lies strictly within the 30 degree angular cone at either endpoint around its edge ray, since 2 delta=sqrt(3). Distinct unit edges incident to the same original vertex make angle at least 60 degrees, by one-separation of the other endpoints. Their strict cones are disjoint even if the caps lie on arbitrary sides of the edges. The two caps on opposite sides of the same edge are disjoint trivially.

No other graph edge meets the cap: for an edge with disjoint endpoints a point on that edge has distance at most 1/2 to one endpoint, contrary to the above >2/3 bound; an incident edge is excluded by its ray angle. No other graph vertex meets it either. The open cap is connected (intersection of an open disk and half-plane), lies off G, and has points arbitrarily close to the relative interior of the base edge on its specified side. Hence it lies entirely in the incident open face on that side. No convexity or face simplicity is used.

## 2. Exact eligible area after any outside deletion

Let R be a nonempty union of closures of selected bounded polygonal faces of G. Let S=A intersect R, X=A minus S. For each boundary edge e orient inward to its selected side. By the preceding exact-cap and unique-blocker notes, there is at most one candidate x_e in X with projection s in (0,1), exterior height h in [delta,1), and endpoint distances >=1. If present its actual open unit disk cap on the inward side has area c(h)=arccos(h)-h sqrt(1-h^2), lies in the universal cap (by the same single-edge shielding inequality), and lies wholly in int(R). Set c_e=0 when absent. Distances of a conflict point to x_e are strictly less than one by definition. Every forbidden point p in int(R), i.e. one with distance <1 to some x in X, lies in such an actual cap: follow xp to its last boundary crossing, which cannot be an original vertex, and apply the single-edge argument. The same holds for any subset of X. Since the caps are pairwise disjoint, there is now an EXACT area identity, rather than only a union bound. For every C subset X set
    V_C={p in int(R): |p-x|>=1 for all x in X minus C},
    w_x=sum_{e:x_e=x} c_e, W=sum_e c_e.
Then
    area(V_C)=area(R)-W+sum_{x in C} w_x.
There is no missing area from graph edges or boundary vertices (null sets); all full actual caps lie inside R. In particular a deleted blocker frees its entire cap, including when the same blocker shields several edges.

## 3. Each outside site's weight is strictly smaller than one lattice cell

Every endpoint of any edge blocked by x lies at distance in [1,sqrt(2)) from x, since 0<s<1 and h<1. For two distinct such endpoints with radial lengths r,t in [1,sqrt(2)), one-separation gives cosine of their smaller angular difference <=(r^2+t^2-1)/(2rt)<=3/4. The latter expression is nondecreasing in each variable on [1,sqrt(2)] (partial numerator r^2-t^2+1>=0 and symmetrically), so the maximum occurs at r=t=sqrt(2). Since arccos(3/4)>2*pi/9 (or use arccos(3/4)>pi/5 for a weaker bound; the 8 bound follows from cos(2*pi/9)>3/4), at most eight such endpoints occur around x. For a blocked unit edge, the two endpoint radii are >=1, so its angular difference is <=pi/3: r^2+t^2-1>=rt follows from (r-t)^2+rt>=1. A unit edge must join consecutive endpoints in their cyclic order, since otherwise the smaller angular arc would contain an intermediate endpoint, giving two angular gaps each >=arccos(3/4)>pi/6. Thus at most eight blocked edges per x (also true with <=2 endpoints). The elementary bound cos(2*pi/9)>3/4 follows from cos(2*pi/9)>1-(2*pi/9)^2/2>3/4 using pi<22/7.

Writing sigma=pi/6-delta/2, we obtain 0<=w_x<=8 sigma<delta. For the last strict inequality, use delta>6/7 and pi<22/7, giving 4*pi/3<5 delta. Therefore delta-w_x is a strictly positive vertex cost, bounded below by delta-8 sigma.

## 4. Genuine global optimality with a weighted cover

Assume now A is an original globally diameter-minimizing n-point one-separated set of diameter D>1. Let C be ANY vertex cover of the diameter graph induced on X. Every trial packing in V_C is compatible with X minus C; every inserted point is in int(conv(A)) and hence strictly subdiametral to every retained or inserted point. All retained old pairs are also strictly subdiametral by the cover condition. Therefore a packing of |S|+|C| trial sites would contradict original global optimality. Triangular lattice translation averaging and the exact area identity give
    area(R) <= delta*(|S|-1)+W+sum_{x in C}(delta-w_x).
Minimize over vertex covers C of X. This is a weighted diameter vertex cover, with positive costs and no need to delete isolated vertices. The usual unweighted bound from the prior notes follows by taking a minimum-cardinality cover and dropping the nonnegative saved weights. If the eligible area for a minimizing cover is positive, the finite-carrier strict lattice averaging lemma (FACE-LATTICE-DISCREPANCY-EXCHANGE.md) makes the displayed inequality strict. This is an exact globally valid fixed-cardinality comparison; the gain is the cap area of blockers deleted by the same cover used to remove all residual diameter pairs. A patch with enough weighted savings to violate the inequality is impossible in the original optimizer.

For a clean m by k original rhombic grid, with all corner sites in S and angle excess e_ij, the inequality reads
    sum_ij(sin(pi/3+e_ij)-delta) <= delta*(m+k)+W+ min_C sum_{x in C}(delta-w_x).
Equivalently use W<=2 sigma(m+k), or the actual cap deficits. This gives an exact candidate optimization objective for testing patches of a known configuration, not a uniform lower bound on original nonunit gaps.

## Scope
These arguments use ordinary geometry and the earlier written single-edge shielding and uniqueness proofs, not a new kernel theorem. No proof is supplied that the weighted cover cost or angle excess violates the inequality for every original global optimizer. Off-core matching remains unresolved. The unrestricted exact original triangle theorem is open.
