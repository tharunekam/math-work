# Voronoi cap strain, denominator incidence, and strict global shortening

2026-12-13, support for w57-erdos99-20261205. Written mathematical proof; not Lean-verified or independently reviewed. This strengthens VORONOI-WHEEL-MATCHING.md: charge every short nonunit edge to the exact truncated-cell deficit, and count ALL near triangles rather than just a disjoint matching. The comparison at the end gives a genuine fixed-cardinality strict-shortening criterion.

## 1. Exact cap-strain bound

Let A be any finite one-separated planar point set, n=|A|>=3, D=diam(A), r=1/sqrt(3), a0=sqrt(3)/2, kappa=pi/(2 sqrt(3)). For p in A let V_p be its Voronoi cell intersected with the closed radius-r disk at p. A neighbor at distance d<2r cuts out a cap of half-angle theta=acos(d/(2r)) in (0,theta0], theta0=pi/6. Distinct open caps are disjoint: if x lies in two, the three sites p,q,s lie within r of x with at least two strict inequalities; the sum of their squared pair distances is 3 sum |p_i-x|^2 - |p+q+s-3x|^2 < 9r^2=3, contradicting one-separation. In particular the half-angles sum to at most pi. Write c(theta)=(theta-sin(theta)cos(theta))/3 and m=c(theta0)/theta0=1/3-sqrt(3)/(2pi). Convexity of c on [0,theta0] gives c(theta)<=m theta. The exact identity is

    area(V_p)-a0 = m(pi-sum theta) + sum [m theta-c(theta)].

All terms on the right are nonnegative. Set x=d^2 and g(x)=m theta(x)-c(theta(x)). Then g(1)=0 and

    g'(x) = [2/3-x/2-m] sqrt(3)/(4 sqrt(x(1-3x/4))).

For 1<=x<4/3 the second factor is >=sqrt(3)/2, since x(1-3x/4)<=1/4. For 1<=d<=L<=1001/1000, the first factor is positive, and the elementary rational bounds pi<22/7, sqrt(3)>433/250 give m<29/500. Thus

    g'(x) >= (2/3-(1001/1000)^2/2-29/500) * 433/500 > 93/1000 = h.

By integration, each incidence of an edge with d<=L contributes at least h(d^2-1). Let E_L be the distinct unordered edges with length <=L and S_L=sum_{e in E_L}(d_e^2-1). The V_p have disjoint interiors and union in conv(A)+B(0,r), of diameter <=D+2r. Isodiametric inequality therefore gives the exact uniform bound

    a0 n + 2 h S_L <= pi(D+2r)^2/4.                        (1)

No global optimality, saturation, unit-contact graph or lattice labels are required for (1).

If A is an ORIGINAL global optimizer, triangular lattice translation averaging implies n>=kappa D^2+1 (otherwise a disk of some diameter strictly below D has mean >n-1 and admits n lattice sites). Thus

    2 h S_L <= pi r(D+r)-a0 <= pi r(D+r).                 (2)

The asymptotically sharp coefficient for this particular cap estimate is h0=g'(1)=3/(4pi)-sqrt(3)/12>0. For L tending to 1, use the positive minimum h(L)=min_{1<=x<=L^2} g'(x) in (1)-(2); continuity gives h(L)->h0. No claim of optimality among all possible area estimates.

## 2. Incidence rather than matching arithmetic

For 0<eps<=1/1200 put L=1+12eps and let b count original sites with fewer than six neighbors of length <=1+eps. As proved in VORONOI-WHEEL-MATCHING.md, each such site has truncated-cell deficit >=pi sqrt(3) eps/81: apply convexity to cap angles <=acos((1+eps)/(2r)), and integrate the derivative of c(theta)/theta, which is >=8theta/(9pi) on [pi/12,pi/6]. With (1) before dropping the cap deficits, genuine optimality gives b<=27(D+r)/eps.

The graph H of edges of length <=L<=1.01 is plane (crossing segments of length <sqrt(2) force a cross-endpoint distance <1), has maximum degree six (its cap half-angles are >pi/7), and each good site lies in six triangular cycles. Indeed order its six near neighbors cyclically: separation implies every angle gap >=pi/3-2eps and hence <=pi/3+10eps, so the distance between consecutive neighbors is <=1+12eps by radial projection to the unit circle. A triangular cycle encloses no other site: a point in its closed triangle has a barycentric coefficient >=1/3 and lies within 2L/3<1 of the corresponding vertex unless it is a corner. Thus each edge is in at most two triangles and each vertex in at most six, by the planar cyclic order. The total number of distinct triangles is >=2(n-b).

Assume A contains NO exact unit triangle. Let Q>0 and let X be any set of s exceptional sites such that each squared distance on an H-edge with both endpoints outside X is rational of reduced positive denominator <=Q. Each triangle avoiding X has a nonunit edge, whose squared length excess is >=1/Q by integrality of its numerator. At most 6s triangles meet X and each nonunit edge serves at most two of the remaining triangles. Consequently

    S_L >= (n-b-3s)/Q.                                    (3)

The statement is still valid when the right side is negative. More generally call an H-edge "bad arithmetic" if its squared length is irrational or rational of reduced denominator >Q. Unit edges are never bad for Q>=1. Each triangle has either a bad-arithmetic edge or a nonunit rational edge with denominator <=Q, so the number of bad-arithmetic edges is at least n-b-Q S_L. Every vertex cover of the bad-arithmetic graph has size s satisfying (3).

Combining (2)-(3) yields the original optimizer obstruction

    3s >= n-b - Q*pi*r(D+r)/(2h).
    s/n >= (1-b/n-(Q/D)(1+r/D)/h)/3.                      (4)

The last inequality uses n>=kappa D^2 and pi*r=2kappa. For an unbounded sequence of hypothetical triangle-free original optimizers, take eps->0 with D eps->infinity. Then b/n->0 and h(L)->h0. If Q/D<=lambda<h0, every such exceptional set has liminf s/n >= (1-lambda/h0)/3. In particular this is a vertex-cover obstruction on original near edges; it does not treat all nonunit gaps as equal and is not merely the single-edge upper window bound. Irrational edges must be covered as well.

## 3. Explicit improvement over the prior arithmetic criterion

Take D>=24,000,000, eps=2000/D, L=1+24000/D<=1.001, h=93/1000, Q=D/14. Then b/n <= (27/(2000*kappa))(1+r/D)< 2/125 (use kappa>9/10 and r<1). Further,

    (Q/D)(1+r/D)/h = (500/651)(1+r/D) < 769/1000.

Equation (4) implies s/n > (1-2/125-769/1000)/3 = 43/600 > 1/14.

Hence for every original optimizer of this diameter, if discarding at most floor(n/14) original sites makes the remaining squared distances of length <=1+24000/D rational with reduced denominator <=D/14, the ORIGINAL set contains an exact unit triangle. This gives both a larger exception allowance and a larger denominator cutoff than the previous n/19 narrow-window result, but its arithmetic hypothesis concerns a wider distance window and it has a much larger diameter cutoff. It is not an unconditional improvement of the Lean theorem. It does not say that every near matching edge exceeds D/14 in denominator.

## 4. Independent constructive comparison using the same incidence bound

This part applies to ANY finite one-separated triangle-free configuration, not necessarily optimal. Suppose D>=24,000,000, eps=2000/D, b<=n/60 and there is an exceptional set X as above with s<=n/16 and Q<=D/14. By (1) and (3),

    n(a0 + a/D) <= pi(D+2r)^2/4,
    a=2*(93/1000)*14*(1-1/60-3/16)=41447/20000.

Put A0=a/a0. Elementary rational bounds 1.732<sqrt(3)<1.74 give 2.38<A0<2.5 and 4r<2.32. With t=1/100, expand

    (D-t)^2 (1+A0/D) - (D+2r)^2
      = (A0-2t-4r)D + t^2 - 2t A0 + t^2 A0/D -4r^2
      > D/25 - 1/20 - 4/3 > 0.

The last inequality holds already for D>=100. Therefore

    n < kappa (D-1/100)^2.

Translating a triangular lattice of unit separation against the disk of diameter D-1/100 gives mean population greater than n, so some translation contains at least n sites. Select n of them and normalize down if their attained minimum distance exceeds one. This is an actual same-cardinality competitor with diameter at most D-1/100. No inference that a triangle in the new packing lies in the old one is made.

For any original optimizer with D>=24,000,000 the b<=n/60 hypothesis follows from the preceding wheel bound; the obstruction is then the unresolved arithmetic condition on the original near-edge graph. In particular a uniform small dilation can have arbitrary irrational squared lengths; (3) does not charge them by a positive lower bound. To close the unrestricted root one still needs to force the arithmetic/exception hypothesis or replace it by a true exchange controlling arbitrarily tiny positive gaps. No unrestricted theorem, new Lean kernel acceptance, or upstream submission is claimed.
