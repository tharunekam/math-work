# Angular cap missing-degree deficit and narrower arithmetic matching
2026-12-13. Supporting w57-erdos99-20261205 generation 5. Written mathematics, conditional on the prior wheel and geometric Tutte--Berge results. No new kernel acceptance or independent review is asserted.

## 1. Universal local missing-degree charge (new)
Put r=1/sqrt(3), alpha0=pi/6, f(t)=t-sin(t)cos(t). At a site p of any finite one-separated packing, truncate its Voronoi cell by B(p,r). Each neighbor of distance d<=2r cuts a circular cap of half-angle alpha=acos(d/(2r)) in [0,alpha0] and area r^2 f(alpha). The open angular arcs on the radius-r circle are disjoint: a point in two such arcs would be at distance r from p and strictly less than r from the other two sites. Among three radial directions from that point some gap is <=120 degrees. For radial lengths <=r the maximum distance at such an angle is <=sqrt(3)r=1, with equality only when both radii are r and the angle is 120 degrees. At least one member of that pair is strictly inside the circle, so their distance is <1, a contradiction. Thus sum alpha<=pi, and the cap areas have disjoint interiors (or use the same radial argument for an interior intersection). The regular hexagon baseline area is a0=pi r^2-6r^2 f(alpha0)=sqrt(3)/2.

For 0<eps<=1/1200 let k count neighbors with d<=1+eps, and set alphaE=acos((1+eps)/(2r)), sE=f(alphaE)/alphaE, s0=f(alpha0)/alpha0. Then k<=6 by the near-graph degree lemma. Since f is convex on [0,alpha0] and f(0)=0, f(t)<=sE*t for t<=alphaE; for t in [alphaE,alpha0], f(t)-sE*t<=f(alpha0)-sE*alpha0 by convexity and nonnegativity of the latter endpoint. Therefore
    sum f(alpha) <= sE*pi + k*(f(alpha0)-sE*alpha0).
Consequently the truncated-cell deficit is at least
    (6-k)*r^2*(f(alpha0)-sE*alpha0).

We have f'(alphaE)=2-(3/2)(1+eps)^2 >= 497/1000.
Also sE<=s0=1-3sqrt(3)/(2pi)<174/1000, using sqrt(3)>1732/1000 and pi<22/7.
From f(alpha0)-f(alphaE)>=f'(alphaE)*(alpha0-alphaE), and subtracting sE*(alpha0-alphaE), we get
    f(alpha0)-sE*alpha0 >= (323/1000)*(alpha0-alphaE).
The derivative of acos(d/(2r)) with respect to d is -1/sqrt(4/3-d^2), so alpha0-alphaE>=sqrt(3)*eps. Hence
    area(V_p)-a0 >= (6-k)*(186/1000)*eps.             (A)
Indeed (323/1000)*(1732/1000)/3 > 186/1000. This holds at every original site; no global optimality or full wheel is required for (A). It charges each missing close neighbor rather than just the number of bad sites.

## 2. Joint charge and arithmetic consequences
Keep the notation of JOINT-CAP-TUTTE-BUDGET.md (same branch). Let b be the number of sites with k<6, B=sum_{k<6}(6-k)>=b, and S the squared-length excess summed on good-good edges of the wider graph H (radius 1+12eps). At a good site use the previously proved cap-loss charge h=143/1000 on each incident good-good edge (no seventh cap); at a bad site use (A), not the previous c=pi sqrt(3)/81. The sites charged are disjoint, so
    a0*n + (186/1000)*eps*B + 2h*S <= pi*(D+2r)^2/4.
The geometric matching inequality remains 3m>=n-3b-QS for the maximum matching of irrational/high-denominator good-good edges at cutoff Q. Because B>=b, the same absorption argument works whenever Q*(186/1000)*eps>=6h.

Set D>=78000 and eps=65/D. Then eps<=1/1200 and for Q>=D/14,
    Q*(186/1000)*eps >= (65/14)*(186/1000) > 6*(143/1000).
For original global optimizers use n>=pi*D^2/(2sqrt(3)), giving
    m/n >= (1-(Q/(h*D))*(1+r/D))/3.
With r<1, the four strict ratio inequalities from the previous note hold already at D=78000 (rational arithmetic):
    Q=D/14 -> m>n/6;
    Q=D/10 -> m>n/10;
    Q=D/9  -> m>n/14;
    Q=3D/25 -> m>n/19.
All are separate matchings, strictly nonunit, with lengths <=1+65/D and irrational squared distances or reduced rational denominators >Q. This improves the previous 200/D and D>=240000 written result, without changing its thresholds. It is not a substitute for the formal 8/D theorem.

The earlier strict-shortening comparison also applies at this cutoff: for ANY triangle-free one-separated A with D>=78000 and m(G_{D/10})<=n/12, the joint inequality gives n(a0+(429/200)/D)<=pi(D+2r)^2/4. With delta=3/40 and (429/200)/a0>99/40, the difference (D-delta)^2*(1+(429/200)/(a0*D))-(D+2r)^2 is greater than (3/200)D-297/800-4/3>0. Lattice translation averaging and if necessary rescaling give exactly n sites with minimum distance one and diameter <=D-0.075. Thus genuine original global optimality forbids the small matching in the specified window.

## 3. Limits
The stronger local missing-degree inequality is unconditional; its matching and shortening uses the prior written geometric incidence and good-wheel cap results. No bound from global optimality on the arithmetic-exception matching has been derived. The root remains open. The new result does not identify an exact unit triangle in an arbitrary original optimizer. No new Lean verification of this geometry is claimed.
