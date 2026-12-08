# Sharp typical pair-fiber affine-dimension threshold

Follow-up to RESEARCH.md, exact periodic-cylinder rank. This proves a matching lower threshold, uniformly in every nonzero direction, for random quadratic templates. It concerns compatibility, not survival of monochromatic sets under arbitrary switches.

Write f_h(r)=E(h+r)-E(r)+C(r,3), where E(m)=3C(m,3)+2C(m,4). For a fixed h-space H and an r-simplex T anchored at zero in a complement of H, let R(T+H) be its tetrahedron parity row space, contained in exterior^2(exterior^2(span(T)+H)), the dual space of alternating polar forms. The exact rank is f_h(r).

## Sharp intersection bound

Fix H and a complement U. Let T,T' be anchored simplexes of possibly different dimensions r,s in U, with t=dim(span(T) intersect span(T')). Then

dim(R(T+H) intersect R(T'+H)) <= f_h(t).

This follows from the same coordinate-pivot method as W163's prior correlated-simplex theorem, now for the exterior-square parity rows. Each parity row has the form p wedge q + p wedge r + q wedge r in the outer exterior square. Choose a basis adapted to the intersection of W=H+span(T) and W'=H+span(T'). The corresponding bases of exterior^2(exterior^2 W) and exterior^2(exterior^2 W') intersect in exactly the basis of exterior^2(exterior^2(W intersect W')). This can be seen directly by indexing the outer wedge basis by unordered distinct inner wedge basis elements. Thus the common row space lies in the outer double exterior square of H+(span(T) intersect span(T')).

In the simplex basis of span(T), select t coordinate pivots inducing an isomorphism on the t-dimensional intersection, and project onto those coordinates, fixing H. This map is injective on the common span of vertices, so both exterior-square operations preserve injectivity on its double exterior square. Every vertex of T+H projects to a vertex of a cylinder over the t-simplex on the retained basis coordinates; discarded simplex basis points collapse to zero in the complement. A projected tetrahedron row is either zero (repeated projected vertex) or a tetrahedron row of that smaller cylinder, because the parity formula commutes with linear projection. Hence the image dimension is at most f_h(t), proving the bound. It is sharp for coordinate-aligned simplexes sharing t basis points: the common smaller cylinder supplies all f_h(t) independent rows. The row space always contains the rows of H itself, of dimension E(h).

## Second moment for fixed period

Let m tend to infinity and fix h. Choose H, condition on H being compatible (a vacuous condition for h=0,1,2), and fix U a complement of dimension m-h. Count ordered linearly independent r-tuples of U whose simplex cylinder with H is compatible. Every tuple has conditional probability p=2^(-(f_h(r)-E(h))), by the exact rank. For two tuples, the joint-to-product probability ratio is 2^(i-E(h)), where i is the intersection dimension of their parity row spaces. This is because their linear constraints all have zero right-hand sides and the row space of H is already conditioned to zero.

Independently sample each tuple uniformly from the ordered independent tuples. Fix the first span. Before conditioning the second tuple on independence, a draw has probability at most 2^(2r)/(2^(m-h)-1) of belonging to the sum of the first span and the preceding second-tuple span. For t hits use repeated conditional probability and a union bound over t draw positions. Independence of the second tuple has probability >=1-r 2^r/(2^(m-h)-1)>=1/2 for large m. Therefore
Pr(intersection dimension >=t) <= 2 (r 2^(2r)/(2^(m-h)-1))^t.
Put M=log2(2^(m-h)-1)-2r-log2 r=m-O_h(sqrt(m)).
For Z the witness count, the exact intersection bound yields
Var(Z)/(E Z)^2 <= 2 sum_{t=1}^r 2^(-t M + f_h(t)-E(h)),
omitting every t for which f_h(t)=E(h). In particular t=0 contributes nothing because the intersection rank is exactly E(h). For fixed h, f_h(t)-E(h)=((2h+1)/6)t^3+O_h(t^2+t). Take r=floor((1-eps)*sqrt(6m/(2h+1))). For t>=1 the exponent is <=-Omega_eps,h(t m) for sufficiently large m, by bounding the cubic divided by t by (1-eps)^2 m and the lower-order terms divided by t by O_h(sqrt(m)). This proves conditional existence with probability tending to one for every fixed H, matching the upper leading constant in RESEARCH.md. This conditional claim does not assert uniformity over all h-spaces when h>=2.

## Uniformity over every direction

For h=1 the exact function is f_1(t)=3 C(t+1,3)=(t^3-t)/2, E(1)=0, and the t=0,1 terms vanish. Take r=floor((1-eps)*sqrt(2m)). At t=2 the exponent is -2m+O(sqrt(m)). For 3<=t<=sqrt(m/2), the cubic divided by t is at most m/4, so the exponent is <=-(9/4-o(1))m. For t>sqrt(m/2), use r^2/2<=(1-eps)^2m to obtain exponent -Omega_eps(m^(3/2)). Summing at most r terms gives conditional failure probability <=2^(-2m+O_eps(sqrt(m))) by Chebyshev, and no conditioning is needed for h=1. A union bound over all 2^m-1 directions therefore still has failure probability tending to zero.

Combining with the upper theorem from RESEARCH.md, with probability tending to one, simultaneously for every d!=0, the maximum affine dimension of the set of occupied d-pair fibers among all compatible S is (sqrt(2)+o(1))*sqrt(m) (in the usual fixed-epsilon two-sided asymptotic sense). The lower witnesses are doubled affine simplexes and contain 2(r+1) vertices. The upper bound applies to arbitrary compatible sets, even nonperiodic and nonlinear ones. No root proof: an arbitrary adaptive pair switch can destroy the monochromaticity of these compatible witnesses; compatibility is only a necessary condition. The next challenge is controlling such switches in the sparse/Sidon or near-threshold cylinder regime. External originality unconfirmed.
