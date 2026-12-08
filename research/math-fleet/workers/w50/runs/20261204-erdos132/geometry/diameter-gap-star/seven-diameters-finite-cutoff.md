# An explicit finite cutoff for the saturated seven-edge two-star case

Continue the exact two-disjoint-star geometry from [the preceding proof](seven-diameters-two-disjoint-stars.md). If its unit class is frequent, then n≥92 forces a second rare distance. This bound is for seven diameters in two *disconnected* stars. The separate all-configuration result for D≥√2 is used only to give the uniform numerical cutoff 92; the bound 111 below does not need that size restriction.

Let a,c be the two hubs, x their ordinary equilateral completion, and u,v the two high leaves with unit contacts to the opposite hub. There are six unit-active diameter endpoints and nine diameter endpoints in total. All n−9 ordinary sites are on the boundary of the intersection K of the six closed unit disks about the active endpoints. Every genuine arc switch of this body is occupied by an ordinary site, because Σ(deg−1)=6 reaches the full six-disk boundary excess. If n−9≤1 there is no need for the estimate. Otherwise K has interior, and each positive-length boundary arc has angular extent less than π.

All of K lies in the unit disk about x. Each genuine arc endpoint is an ordinary site, hence within one of x. Any strict middle point of an active unit-circle arc is strictly within one of x by the arc argument; x is distinct from its defining center. Convexity fills in the boundary. Thus K lies in the Reuleaux triangle on a,c,x. The points a,c are outside K, since each has a diameter mate among the six defining centers. No point of K is at unit distance from x: this fails for every occupied corner because x has no ordinary unit mate, and the arc argument rules it out at all smooth boundary points. A unit-distance pair inside the Reuleaux triangle requires a corner as one endpoint. Consequently K has diameter e<1.

Both endpoints of every e-diameter are genuine arc switches. Indeed, for any fixed y∈K the distances from y to the endpoints of a boundary arc are at most e<1. At a strictly intermediate point the standard radial arc identity gives distance strictly below e, since the unit arc radius squared plus the squared distance from y to its center exceeds e². This argument also covers singleton-disk contacts lying strictly inside a genuine arc. There are at most six genuine switches, all in A. Therefore e is actually realized, and its ordinary–ordinary multiplicity is ≤6 by the planar diameter bound. Inside the nine diameter endpoints, e has at most 9 pairs by the subdiameter degree-two bound.

There are initially 9×6 ordered choices (p,q) with p any diameter endpoint and q any unit-active endpoint. Every e-edge from p to an ordinary site must be seen at an intersection of the e-circle about p and a unit circle about some such q. For the six cases p=q there are none. All other pairs give at most two, for a provisional 96 cross edges. Thus m(e)≤6+9+96=111 whether or not the previous √2 theorem is used.

## The forced vertical witness

For 1<D<√2 put t=(D²−1)/2, 0<t<1/2, and H=sqrt(3/4+t−t²). The high leaves are u=(1/2−t,H), v=(1/2+t,H). Their lower unit-circle intersection is

    y=(1/2,H−sqrt(1−t²)).

This point lies strictly inside the disks about a and c. Indeed 0<H≤1 and H≥√3/2; its height is between √3/2−1 and 1−√3/2. It also lies strictly in both remaining disks about the two low leaves. To see this, the argument β of y about a satisfies β<π/6, since its height is at most 1−√3/2<1/(2√3). The available a-leaf angles range between π/3−λ and λ, with λ>π/6. Every θ in that interval other than λ has |θ−β|<|λ−β|: the midpoint of these interval extremes is π/6>β. The squared distance to y thus increases strictly to its maximum at the high endpoint λ. In particular the low a-leaf is strictly closer than v, which is at unit distance. Reflection handles the other family. Consequently y is an actual switch between two non-tangent arcs, hence an occupied ordinary point. Since x=(1/2,√3/2), we get

    e ≥ |x−y| ≥ √3−1.

## Counting the short-circle intersections

Whenever two possible ordinary intersections of the circles about p,q occur, their separation must be at most e. Put d=|p−q|. Their separation, for a nondegenerate intersection, equals 2e sin α where cos α=(d²+e²−1)/(2de). For d=1, cos α=e/2≤1/2, so distinct intersections would be farther apart than e. For d=D, 1<D<√2 and e≥√3−1 imply 0<cos α<√3/2. In detail d²+e²−1−√3de is increasing in d on [1,√2] because 2d>√3 e. Its upper bound 1+e²−√6 e is negative throughout [√3−1,1]: its smaller root (√6−√2)/2 is below √3−1, and its larger root exceeds one. So an ordered center pair at either unit or diameter separation contributes at most one ordinary intersection.

Among the 48 nonidentical ordered center pairs, the four unit edges of the six active endpoints give eight such ordered pairs. The seven diameter edges give another eleven: each of the seven leaf-to-hub choices has active q, and the reverse choice is also counted for the four active leaves. They are disjoint. Hence the 96 provisional cross edges drop to ≤77, and

    m_A(e) ≤ 6 + 9 + 77 = 92.

For n≥92 this is a second rare class, since e<1<D. If 1 is already rare there is nothing to prove. For D≥√2 one may instead use the independently recorded all-gap theorem. For lower n the configuration is constrained by both saturation and the two-trapezoid geometry, but this counting argument does not alone exclude it.
