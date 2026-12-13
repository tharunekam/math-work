# Truncated Voronoi cells force almost-hexagonal wheels and a larger nonunit matching

Written mathematics, w57 supporting handoff. This concerns every ORIGINAL globally diameter-minimizing one-separated n-point set A in the plane, with n>=3 and diameter D. No new Lean acceptance, independent review or root proof. The radius window is wider than the earlier 8/D theorem; do not replace the earlier result with this one.

## 1. Local deficit with no saturation or triangulation hypothesis

Put r=1/sqrt(3), theta0=pi/6, c(theta)=r^2(theta-sin(theta)cos(theta)), m=c(theta0)/theta0. For p in A let V_p be its closed Voronoi cell intersected with B(p,r). A neighbor q at distance d<2r removes an open circular cap of half-angle theta=acos(d/(2r)) in [0,theta0], of area c(theta). Caps have pairwise disjoint interiors, including on the boundary circle: if x is in two open caps then |x-p|<=r, |x-q|<|x-p|, |x-s|<|x-p|. For three such sites the identity sum of the three squared pair distances =3 sum of squared distances to x - |p+q+s-3x|^2 yields a strict upper bound 9r^2=3, contrary to separation. Hence sum theta<=pi, and the exact area is pi*r^2-sum c(theta). Zero caps at distance 2r may be omitted. The function c is convex on [0,theta0], c(0)=0, so c(theta)<=m theta. This proves area(V_p)>=pi*r^2-m*pi=sqrt(3)/2.

For 0<eps<=1/1200, call p good if at least six other sites lie at distance <=1+eps; let b be the number of nongood sites. Set theta1=acos((1+eps)/(2r)), m1=c(theta1)/theta1. For nongood p, the near caps have total half-angle X<=5 theta0. The other caps have total half-angle at most pi-X, and area per half-angle at most m1. Thus area(V_p)-sqrt(3)/2 >= (m-m1)(pi-X)>=(m-m1)theta0.

For h(theta)=c(theta)/theta, h'(theta)=r^2 (sin(2theta)-2theta cos(2theta))/(2theta^2). The numerator is integral_0^{2theta} t sin(t) dt. Using sin(t)>=2t/pi on [0,pi/2] gives h'(theta)>=8theta/(9pi). Here theta1>=pi/12 (e.g. cos(pi/12)>=1-pi^2/288 > (1+1/1200)sqrt(3)/2). Thus m-m1 >= (2/27)(theta0-theta1). The derivative of acos(d/(2r)) has magnitude >=sqrt(3) for d>=1 up to 2r, so theta0-theta1>=sqrt(3)eps. Every nongood p therefore has area deficit >=pi sqrt(3)eps/81.

## 2. Original global optimality bounds the total deficit

Write kappa=pi/(2sqrt(3)). For any d<D, translating a unit triangular lattice relative to a disk of diameter d gives mean lattice site count kappa*d^2 (integrate over a fundamental cell of area sqrt(3)/2). Every translate contains at most n-1 sites, otherwise selecting n points and scaling down by their minimum separation if necessary produces a competitor of diameter <D. Taking d up to D gives n>=1+kappa*D^2. This uses true global optimality, not local jamming. The V_p have disjoint interiors and lie in conv(A)+B(0,r), a convex set of diameter <=D+2r. The classical isodiametric inequality bounds its area by pi(D+2r)^2/4. Combining these observations, sum_p(area(V_p)-sqrt(3)/2) <=pi*r*D+pi*r^2 (discarding the extra -sqrt(3)/2). In particular

    b <= 27 (D+r)/eps.                                      (1)

All but this many ORIGINAL sites have six near neighbors; no auxiliary inserted sites are counted.

## 3. Wheels in a slightly wider graph

Let delta=12eps<=1/100, L=1+delta, and H the simple graph on A with edges at distance <=L. For each neighbor in H its cap has half-angle >=acos(L sqrt(3)/2)>pi/7: cos(pi/7)>=1-pi^2/98 > (101/100)sqrt(3)/2. Disjoint caps then imply degree <=6. In particular a good center has exactly six near neighbors, and these exhaust its H-neighbors.

Order those six neighbors cyclically. If consecutive radii are a,b in [1,1+eps] and gap alpha, one-separation gives 1<=eps^2+4(1+eps)^2 sin^2(alpha/2). Hence sin(alpha/2)>=(1-eps)/2, since sqrt((1-eps)/(1+eps))>=1-eps. In particular alpha>=2asin((1-eps)/2)>=pi/3-2eps by the derivative bound asin'(t)<=2 on [0,1/2]. All six gaps sum to 2pi; each is at most pi/3+10eps. Radially projecting the neighbors onto the unit circle and using the triangle inequality gives their consecutive distances <=2eps+2sin(alpha/2)<=1+12eps (Lipschitz bound on 2sin(alpha/2)). Each good center therefore belongs to six distinct triangles of H, all of whose sides lie in [1,L]. Counting triangle-center incidences gives at least 2(n-b) distinct triangles. This is a wheel statement, not merely a count of disjoint triangles.

## 4. Matching bound in every triangle-free original optimizer

H is embedded by straight segments without crossings. A proper crossing would make a convex quadrilateral whose diagonals have length <=L<sqrt(2), but some interior angle is >=pi/2 and its adjacent sides have lengths >=1, forcing the opposite diagonal >=sqrt(2). Collinear overlap or an edge passing through a third site is impossible since L<2. Every triangular cycle bounds an empty triangle: any point in its closed triangle other than the three vertices has barycentric coefficient >=1/3 at some vertex, hence distance <=(2/3)L<1 from that vertex. So each triangle at a vertex corresponds to a consecutive pair in the cyclic order of its H-neighbors. A triangle containing an edge uv occupies one of at most two sides of that edge. At either endpoint of uv, at most four triangles can avoid that edge: if degree d>=3, there are at most d-2 consecutive pairs not using the other endpoint; if d<=2 there are none. Consequently the union of the triangles incident to u or v has size at most 4+4+2=10.

Assume now A contains no exact unit equilateral triangle. Let M be any inclusion-maximal matching in the subgraph of H consisting of strictly nonunit edges. Every triangle of H has a nonunit edge, and at least one endpoint of that edge belongs to M (otherwise M was not maximal). All triangles are therefore covered by the union of the triangle incidences of the matched edges. Each covers at most ten. Combining with section 3 proves

    |M| >= (n-b)/5 >= (n-27(D+1/sqrt(3))/eps)/5.           (2)

No graph matching theorem beyond greedy maximality is needed. This is a cardinality bound for pairwise vertex-disjoint ORIGINAL nonunit near edges, not a bound on the total excess, and it uses no new optimizer.

For eps=1000/D and D>=1,200,000, the eps restriction holds. From n>=kappa D^2, kappa>0.8 and D+r<2D, we have b<=0.054 D^2<n/6. Thus any such triangle-free optimizer admits MORE THAN n/6 vertex-disjoint edges in (1,1+12000/D]. For every matched edge with rational squared distance a/q in lowest terms, the numerator a-q>=1 and hence

    q >= D^2/(24000 D+144000000).

Equivalently an exact unit triangle is forced if at most floor(n/6) sites must be discarded to ensure that all remaining near squared distances have reduced denominator strictly below this bound (and are rational). In any unbounded sequence, choosing eps tending to zero with D*eps tending to infinity gives b=o(n) and |M| >= n/5-o(n), with edge lengths tending to 1. This is a different quantitative tradeoff, not a stronger denominator exclusion at fixed 8/D.

## 5. Remaining gap and possible use

The near graph H has triangular wheels at all but O(D/eps) sites, and is planar with maximum degree six. An exact unit triangle-free contact graph cannot realize every edge of those wheels. This provides a larger original matching and local angle structure to which a phase-coherence or exchange argument could be applied. But neither the cap deficit nor the matching bound forces any excess to vanish exactly. A slightly dilated lattice is a warning against inferring exact contacts merely from small deficits; original optimality was used only to bound total deficit. A strict shortening or another genuinely exact argument is still needed. Prior pinned 8/D n/14 and n/19 proofs remain separate. No claim of formal verification of this proof.
