# At most two primary penultimate contacts

Let a finite planar set have largest and second-largest distinct distances \(D>L>0\). Let \(E\) be the set of all endpoints of diameter pairs and let \(U\) consist of the remaining sites. Assume
\[
D<\sqrt{3}\,L.
\]
Every site of \(U\) has at most two distance-\(L\) neighbors in \(E\). The statement requires no cyclic-interval hypothesis, graph-cover hypothesis, or restriction on the number of sites.

## The middle contact on a short circle arc

Suppose \(uA=uB=uC=L\), with three distinct contacts, and place \(u\) at the origin. Set \(W=A+B+C\). Each pair satisfies \(X\cdot Y>-L^2/2\), since its squared distance is at most \(D^2<3L^2\). Consequently \(X\cdot W>0\) for each contact \(X\). Thus \(W\ne0\), and all three contacts lie in the open half-plane with normal \(W\). Label them \(A,B,C\) in order on the circle arc in this half-plane.

The outer chord \(AC\) is strictly longer than \(AB\) and \(BC\). Consequently \(AB,BC<D\), so both inner chords are at most \(L\).

Place \(u\) at the origin. The ray through \(B\) meets the open segment \(AC\). Strict convexity of the circle gives
\[
B=\alpha A+\beta C,\qquad
\alpha,\beta>0,\qquad \alpha+\beta>1.
\]
If a site \(V\ne u\) satisfies \(VA,VC\le L\), then
\[
2A\cdot V\ge |V|^2,\qquad 2C\cdot V\ge |V|^2.
\]
Therefore
\[
|B-V|^2
 =L^2+|V|^2-2B\cdot V
 \le L^2-(\alpha+\beta-1)|V|^2<L^2.
\]

## A middle contact cannot be a primary endpoint

Suppose the middle contact \(B\) belongs to \(E\), and take a diameter mate \(V\) of \(B\). The strict inequalities \(AB,BC<D\) show that \(V\) is distinct from \(A,C\). The preceding calculation shows that \(VA=D\) or \(VC=D\). Reverse \(A,C\) if necessary so that \(VA=VB=D\).

The point \(u\) lies in \(U\), so \(uV\le L\). Scale \(L\) to one and put
\[
A=(-s/2,0),\quad B=(s/2,0),\quad u=(0,h),\quad V=(0,k).
\]
Here \(0<s\le1\), \(h^2+s^2/4=1\), and \(k^2+s^2/4=D^2\). Reflect to make \(h>0\). Then \(h\ge\sqrt3/2\) and \(|k|>h\). The inequality \(|k-h|=uV\le1\) forces \(k>h\).

If \(VC=D\), the distinct circles about \(u,V\) contain all three contacts. Their circle equations give a common line, which meets either circle in at most two points, a contradiction.

Otherwise \(VC\le1\). Write \(C=(x,y)\). Subtracting \(uC^2=1\) from \(VC^2\le1\) gives \(2y\ge h+k\). It follows that
\[
\begin{aligned}
CA^2+CB^2
 &=s^2+4hy\\
 &\ge s^2+2h(h+k)\\
 &=4+2h(k-h)>4.
\end{aligned}
\]
On the other hand, \(CA\le D\), \(CB\le1\), and \(D^2<3\), so the same sum is less than four. This contradiction proves that the middle contact is outside \(E\).

The argument proves a stronger local statement. Among any three distance-\(L\) neighbors of an outsider, the middle neighbor on their short circular arc cannot be a primary endpoint. Taking three proposed primary neighbors proves the two-contact theorem.

The normalized short-side calculation is recorded in FivePointGap.third_contact_with_short_side and FivePointGap.no_third_contact_with_short_side at commit 1101c70459aef4a7b11f9eb249593de7bc879c52. Its Lean verification is pending native execution.

## Edges incident to the outsiders

Write \(c(u)\) for the number of old distance-\(L\) contacts of \(u\in U\). Each \(c(u)\le2\).

If \(c(u)=2\), with contacts \(A,B\), every outsider \(v\) at distance \(L\) from \(u\) lies between \(A,B\) on that short circle arc. Otherwise a primary endpoint would be the middle of the three contacts. For any other outsider \(w\ne u,v\), both \(wA,wB\le L\), since \(w\) is no diameter endpoint. The positive-combination calculation gives \(vw<L\). Thus every outsider neighbor of a two-contact outsider has degree one in the outsider distance-\(L\) graph.

Let \(a\) outsiders have two primary contacts and \(b=|U|-a\) have at most one. Every edge joining these groups can be charged to its distinct endpoint in the latter group, which has degree one. Remove those charged vertices. The remaining graph on the latter group has at most as many diameter edges as vertices by the planar diameter-edge bound. Edges between two-contact outsiders form a matching. Hence
\[
e_L(U)\le b+\lfloor a/2\rfloor,\qquad
e_L(E,U)\le2a+b.
\]
All distance-\(L\) edges touching \(U\) therefore number at most
\[
2|U|+\lfloor a/2\rfloor
 \le2|U|+\lfloor |U|/2\rfloor.
\]

A distance is rare when its multiplicity is at most the number of sites. For a nineteen-site, nine-distance set with at most one rare distance, the diameter is rare and \(L\) occurs at least twenty times. If there are twelve primary endpoints, then \(|U|=7\), giving
\[
e_L(E)\ge20-17=3.
\]

If equality \(e_L(E)=3\) holds, the outside contribution is seventeen. The bound first requires \(a\ge6\). If \(a=6,b=1\), attaining seventeen would require three edges between the six two-contact vertices and one additional edge to the last outsider. The three matching edges already use all six vertices and force their outsider degrees to one, so that additional edge cannot occur. Thus \(a=7\). The outsider graph consists of three disjoint edges and one isolated vertex, every outsider has two primary contacts, and \(L\) occurs exactly twenty times overall.

## Scope of the search constraint

The new primaryPenultimateFrequency propagator applies the last count to the full primary endpoint set in a hypothetical nineteen-site, nine-distance, one-rare board. It checks for an induced pair of diameter edges before using the ratio hypothesis. Four cross distances at most \(L\) give \(D^2\le2L^2<3L^2\). Every one of the 340 currently eligible twelve-endpoint orbits passes this guard.

The propagator rejects when fewer than three old pairs can carry the penultimate rank. When exactly three pairs can carry it, all three are forced to that rank. Other geometric and frequency exclusions continue to apply.

## Checks and boundary case

The exact integer-grid check examines all 1,805,155 subsets of four through eight sites in the \(5\times5\) integer grid. Among boards satisfying the strict ratio it checks 9,159,774 outsider instances and finds no violation. An independent abstract graph check verifies the counting bound through seven outsiders. Its 145,800 eligible seven-vertex graphs have maximum outside contribution seventeen, attained precisely by the 105 labeled three-edge matchings with an isolated vertex.

The strict threshold is sharp. An equilateral triangle on the unit circle together with its center has \(D=\sqrt3 L\). The center is an outsider with three primary contacts.

The geometric proof above is an ordinary exact argument. The normalized Lean companions and their transfer to the complete finite-set statement remain subject to native verification.

## Contacts with a common diameter mate

In the residual twelve-endpoint sector, an induced pair of diameters gives \(D^2\le2L^2\), and the primary diameter graph is a forest. Two old contacts \(A,B\) with a common diameter mate therefore satisfy \(AB\le L\). The existing five-point obstruction excludes every third distance-\(L\) neighbor of their outsider center, including another outsider. Such a two-contact outsider is isolated in the outsider distance-\(L\) graph.

Consequently the \(H=3\) equality case requires the six outsiders on its three matching edges to use old contact pairs having no common diameter mate. Only the isolated outsider can use a common-mate pair.

The normalized half-plane and cone lemmas are recorded at commit 59e96bee12cb7294638ffc0508abee61f065f705. The strict cone and positive-weight-mass lemmas are recorded at commit c147de512aa7a01dbfb26b8815992792ed51ba66. Their native verification remains pending.


## Distinct two-contact masks

Two distinct outsiders cannot share the same unordered pair of old L-contacts. Their two radius-L circles intersect at those contacts. The intersection of the corresponding closed disks has diameter equal to the contact chord. Every old endpoint lies in that intersection. Since the contact chord is at most D, equality for any old D-pair forces that pair to be exactly the two contacts. A full primary endpoint set with at least three points is therefore impossible.

The complete arbitrary-plane observer_unique theorem and its finite-set endpoint_card_le_two consequence are in TwoContactUniqueness.lean at e308879386a6c343ece23a0256646ebb49aa3cb6. The proof has no ratio assumption. Native compilation remains pending.

In the H=3 equality case, all seven two-contact pairs are distinct. At least six of those distinct pairs have no common diameter mate, because they belong to the six outsiders on the three outsider L-matching edges. Only the isolated outsider can use a common-mate pair.

ThreeContactGeometry.lean now supplies the full arbitrary-scale finite-set cardinality transport for the original two-contact bound, including translation, scaling, and diameter-mate membership. Its eight exported declarations are included in the native companion grader.
