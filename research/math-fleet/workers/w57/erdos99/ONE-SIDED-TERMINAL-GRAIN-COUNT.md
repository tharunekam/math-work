# One-sided terminal grain count via disjoint normal intervals

2026-12-08 UTC, w57 generation 2. Written mathematics only, not Lean-verified or independently reviewed. This strengthens CONNECTED-GRAIN-BOUNDARY-BUDGET.md and DIAMETER-GRAIN-EXCEPTION-BUDGET.md by counting distinct good original terminal sites rather than pairs whose endpoints are both good. No bound on individual diameter degrees is needed.

## Theorem

Let A be a finite planar one-separated set of diameter D>=1. A terminal is a site with a partner at distance D. Let g terminals be good: each has an assigned point at distance <=epsilon in one of K translated rank-two lattices of minimum distance at least one, 0<=epsilon<=1/16. The K assigned classes are nonempty. Let R count distinct untranslated lattices. If the classes are supported by pairwise disjoint connected embedded polygonal graphs in conv(A), then for every 1<=L<=D,

    g <= 2K+2 + 2*pi*D/L + 50 R L^2 + 800 R epsilon D L.       (1)

For arbitrary classes (no connectivity hypothesis), independently,

    g <= K (2 + 2*pi*D/L + 50 L^2 + 800 epsilon D L).          (2)

Consequently, writing b for the remaining terminals, any sequence of ORIGINAL triangle-free global optimizers with D->infinity obeys liminf b/D>=1 under either (i) connected classes, K=o(D), bounded R and epsilon=o(1), or (ii) bounded K and epsilon=o(1), without connectivity. More generally (i) allows growing R provided K=o(D) and there is L->infinity, L<=D, R L^2=o(D) and R epsilon L=o(1). This improves the prior lower bounds 1/2 and 1/(K+1) under their respective hypotheses.

## 1. One chosen diameter per good terminal

Choose one diameter partner q(p) of each good terminal p, independently, and set v(p)=p-q(p), so |v(p)|=D. For any other site x,
    v(p) dot (x-p) <= -|x-p|^2/2
by expanding |x-q(p)|^2<=D^2. Thus each chosen v lies in its site's open normal cone, uniquely exposing that site. The chosen directions are distinct, in the same cyclic order as their sites on the hull. Also |p-r|<=|v(p)-v(r)| by the crossed-diameter midpoint identity in ROBUST-DIAMETER-GRAIN-OBSTRUCTION.md, section 1. In particular the chosen vectors are one-separated. The circle of radius D therefore has at most a+1 chosen vectors in any arc of length a. These facts apply just as well to the family of choices within any one class. If there are zero or one choices the bounds are immediate. If A is collinear it has at most two terminals; the bounds also hold.

Enumerate the chosen vectors counterclockwise. The outgoing arcs between successive vectors, including the seam, have disjoint interiors and total length 2*pi*D. Discard arcs of angle >=pi (at most two). Also discard gaps where the original endpoint displacement d=r-p has length >L. Each such arc has length >L by the contraction inequality, hence there are at most 2*pi*D/L of them. This is a single global budget, not a budget for every lattice type.

## 2. An angular interval for the endpoint displacement

For a surviving gap, unwrap its start and end directions as phi and phi+alpha with 0<alpha<pi. The two exposing inequalities give
    v(p) dot d < 0,     v(r) dot d > 0.
Consequently the direction of d belongs to the OPEN interval (phi+pi/2, phi+pi/2+alpha) modulo 2*pi. Indeed, after subtracting phi the first inequality places the direction in (pi/2,3*pi/2); the second places it within pi/2 of alpha modulo 2*pi; their intersection is precisely (pi/2,pi/2+alpha). These tangent-angle intervals have disjoint interiors over the entire cyclic family. This uses the original diameter partners, even if they are exceptional or belong to unrelated grains. No approximation of the partners is needed.

Suppose the start and end terminals are assigned to the same grain. The difference z of their two assigned lattice points lies in its untranslated lattice; |z-d|<=2epsilon, |d|>=1, 1<=|z|<=L+1. Nonzero follows from |d|>=1 and 2epsilon<=1/8; the lower bound then follows from minimum lattice distance. The direction of z differs from d by at most 4epsilon/|z|: their dot product is positive and the sine is at most 2epsilon/|z|; use arcsin t<=2t on [0,1/2].

Fix a nonzero allowed z. Every surviving same-grain gap using z has its open tangent-angle interval intersecting the closed angular arc centered at arg z of half-width 4epsilon/|z|. Among the disjoint cyclic intervals, at most two intersect this arc without having their starting tangent in the arc (in fact at most one unless endpoint conventions are included). To see this, cut the circle at the beginning of the arc: intervals with start outside must enter across an endpoint; disjoint interiors preclude more than one per endpoint. The same count is valid for a singleton arc at epsilon=0. Starts inside the arc number at most 1+8epsilon D/|z| by vector separation, and the sharper one-entry count gives at most 2+8epsilon D/|z| total: for a proper positively oriented arc any interval starting outside and intersecting its interior must enter at the initial boundary, while an intersection at the terminal boundary by an interval from outside would have to traverse the whole arc or approach that boundary from its interior. Our intervals are open, so mere endpoint touches do not count. For epsilon=0 at most one interval contains the point. Thus the bound 2+8epsilon D/|z| holds in all cases. Crucially this counts all starts across all phases using that same untranslated lattice, without a term proportional to L for the width of the outgoing gap.

By the half-unit disk count and dyadic annulus estimate in ROBUST-DIAMETER-GRAIN-OBSTRUCTION.md, each untranslated lattice has at most 25 L^2 vectors of length at most L+1 and the sum of reciprocal norms of its nonzero such vectors is <=100 L. Hence for all R types combined the number of surviving same-grain gaps is at most 50 R L^2 + 800 R epsilon D L.

## 3. Connected versus arbitrary classes

In the connected case, the hull word of good class labels has no alternating C,E,C,E subsequence for distinct classes by the disjoint path/Jordan-arc argument in DIRECTION-DEFECT-COMPONENTS.md. Its cyclic change count is <=2K (the compressed linear word length is <=2K-1 by the induction in that note). Discard these changed-label gaps. Adding the two discard budgets in section 1 and the common displacement budget in section 2 proves (1).

For arbitrary classes repeat sections 1 and 2 independently for each class's chosen vectors, rather than the full family. Every gap is now same-grain and each subfamily pays its own two exceptional-angle and 2*pi*D/L long-gap budgets. Its count is <=2+2*pi*D/L+50 L^2+800 epsilon D L, including singleton classes. Sum over K to prove (2). This proof needs no Jordan separation or relation between the phases.

## 4. Global optimizer consequence and remaining obligation

The native-verified original chord count (DIAMETER-COUNT.md, receipt exterior-4d4d51c/exterior-receipt.json) gives m>=2D oriented original diameter pairs for a triangle-free global optimizer with n>=3. By the cyclic start/end contiguity argument of DIAMETER-GRAIN-EXCEPTION-BUDGET.md section 1, m<=2(g+b). Hence b>=D-g. In either bounded-type setting take L=min(D^(1/3),epsilon^(-1/2)), omitting the second term at epsilon=0. Then L->infinity, L^2/D<=D^(-1/3), epsilon L<=sqrt(epsilon). Dividing (1) or (2) by D gives g=o(D), and b/D has liminf at least one. The more general growing-R condition follows directly from (1).

This is a necessary condition on DISTINCT original terminals, stronger than a bound on good-good diameter pairs. Even if only one endpoint of each diameter can be rounded, a linear number of distinct such good terminals is forbidden under the stated grain conditions. It does not follow from interior grid rounding: no result presently forces a linear number of original terminals into bounded approximate lattice types with sufficiently few connected phases. The nonunit matching in the full packing is not excluded. No new optimizer, exact original triangle, native Lean replay, independent review or upstream proof is claimed.
