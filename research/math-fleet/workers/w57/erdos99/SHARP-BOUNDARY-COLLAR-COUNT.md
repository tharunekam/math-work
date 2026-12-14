# Sharp boundary collar count by endpoint-anchored horizontal spacing

2026-12-14 UTC; w57 generation-5 support, run w57-erdos99-20261205. Written mathematics only; no new native geometric acceptance. Strengthens CONVEX-BOUNDARY-EXCESS-PERIODIC-CORE.md and SHAPE-DEFICIT-PERIODIC-CORE-ISLANDS.md. The independent improvement is a one-dimensional packing argument replacing the coarse half-unit disk area charge by an endpoint-anchored integer count.

Let A be finite one-separated with nondegenerate convex hull K, diameter D, perimeter P, and b original boundary sites including collinear ones. Consecutive boundary segments have lengths l_i>=1 and E=P-b=sum_i(l_i-1). Fix 0<=eta<=1/4, put a=(1+eta)/2, r=sqrt(1-a^2), and use the closed erosion K_r. As in the earlier collar proof, for each interior site p outside K_r assign a nearest boundary foot on a consecutive segment. The foot exists on the actual supporting side: a disk of radius equal to the minimum supporting-line slack is inside K and touches the minimizing line. Ties are assigned only once. In local tangent/inward-normal coordinates relative to that segment, p=(x,y) with 0<=x<=l, 0<y<r.

## 1. Exact per-segment count

Let m be the number assigned to this segment. Include its original endpoints (0,0) and (l,0). Every two assigned sites have vertical coordinate difference of modulus strictly less than r; this holds also between each endpoint and any assigned site. Their original Euclidean separation is >=1. Therefore their horizontal coordinate difference in modulus is strictly greater than sqrt(1-r^2)=a. If m>=1, the x coordinates are all distinct, strictly between 0 and l; sort and sum the m+1 successive horizontal spacings, including the first and last endpoint gaps:

    (m+1)*a < l.                                             (1)

Consequently a segment with l<=2*a=1+eta receives no sites. For any bad segment l>1+eta (including m=0), we have the exact integer upper bound

    m <= ceil(2*l/(1+eta))-2,
    m < 2*l/(1+eta)-1.                                       (2)

This counts arbitrary original sites, not only sites from a reference lattice. It does not assume that rectangles from different segments have disjoint interiors.

For eta>0, the identity

    (1+eta)*(l-1)-eta*(2*l-(1+eta))
       = (1-eta)*(l-(1+eta)) >=0

holds on every bad segment. Combining with (2) gives eta*m < l-1. Summing over the assigned segments, with E the total excess across all segments, yields

    number of original nonboundary sites outside K_r <= E/eta.  (3)

The inequality is strict when at least one bad segment exists. If none exists there are no such sites. For eta=0 and E=0, all segments are unit and the no-site conclusion still holds directly from (1). The prior argument only bounded the exterior count by 6 B, with B the total bad length and B<=(1+eta)E/eta. Equation (3) removes that factor entirely.

## 2. Optimized global boundary-core comparison

Use all hypotheses of SHAPE-DEFICIT-PERIODIC-CORE-ISLANDS.md, including the periodic representative packing of density rho<=rho_*=2/sqrt(3), label error eps<=1/4, q exceptions outside the islands, total deep-island area V and perimeter L_U, island count m_U, fundamental cell radius bound c, and periodic count error R_theta. Write kappa=pi/(2 sqrt(3)), Delta=pi*D^2/4-area(K), Delta_P=pi*D-P, t=r-eps, and d=D-2t. For eta>0 replace 6B in that note's (C),(D) by E/eta. For E=0 choose eta=0 and replace the entire collar count by zero. The explicit integer bound in (2) can also be used instead for an observed boundary.

For 0<E/D<=1/16 choose eta=sqrt(E/(2*kappa*D)). Since kappa>1/2, eta<=1/4. Then

    2*kappa*eta*D + E/eta = 2*sqrt(2*kappa*D*E).

The same expression is zero when E=0. If the deep labeling and islands hypotheses hold at this chosen erosion, the upper bound becomes

    n <= kappa D^2 + sqrt(8*kappa*D*E) + 4*kappa*eps*D
        + q + 3*kappa + R_theta + (1/2+rho*(eps+c))*L_U+m_U
        - Delta_P - E
        - rho*(1-theta)*(1-4/D)*Delta
        - (rho_*-rho)*(pi*d^2/4-V).                          (4)

All three kinds of geometric/density savings are retained. This is valid for K_r nonempty; if empty n<=b+E/eta directly, or n=b in the E=0 case. The former sqrt(DE) coefficient 10 is replaced by sqrt(8*kappa)<3 (approximately 2.694). The proof only needs the same periodic-count and convex-geometric inputs as the earlier note.

## 3. Original optimality consequences

With the same external disk surplus gamma=73/10000 for D>400000, global optimality gives n>=1+kappa D^2+gamma D. In a sequence with eps=o(1), q+m_U=o(D), H L_U=o(D), and two independent period lengths <=H=o(D^(1/4)), choose theta=1/2 so R_theta=o(D). On the E/D<=1/16 subsequence the chosen erosion must be nonempty for all sufficiently large D: otherwise n<=b+E/eta<=pi*D+sqrt(2*kappa*D*E)=O(D), with the same direct bound when E=0, contradicting the global quadratic lower bound. Discard the additional savings in (4) and divide by D:

    gamma <= sqrt(8*kappa*E/D)+o(1).

Thus (also allowing the subsequence E/D>1/16) the required asymptotic boundary excess is

    liminf E/D >= gamma^2/(8*kappa)
                 = (73/10000)^2 * sqrt(3)/(4*pi)
                 > 7/1000000.

For the last explicit rational comparison use sqrt(3)>17/10 and pi<22/7; then gamma^2*sqrt(3)/(4*pi)> (5329/100000000)*(17/10)*(7/88)>7/1000000. This is over thirteen times the earlier gamma^2/100 threshold. No new external density theorem has been assumed.

Moreover retaining the -E term strengthens the limiting necessary budget to gamma <= sqrt(8*kappa e)-e on any convergent subsequence E/D -> e<=1/16 with the same errors. Retaining the other savings strengthens it further. As in the earlier note, violation of the finite upper bound compared with the disk surplus constructs a strictly smaller-diameter same-cardinality competitor; merely producing another equally optimal configuration would not suffice.

## 4. Scope

This count is a new purely geometric ingredient independent of the existence of a periodic reference. The improved global comparison is still conditional: original approximate triangle packing and the arithmetic-exception matching have not yet forced coherent periodic labels, defect perimeter control or the required bound on E. No unrestricted exact triangle is proved, and no new Lean or independent-review claim is made.
