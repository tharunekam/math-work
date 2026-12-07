# Exact weighted minimum on the active C6 boundary and its Chvátal graphs

Use the six-landmark notation of C6-boundary-half.md and the site labels of C6-two-scale-active.md (original quotient at commit 58d29f1f83c98eac5dbff61697f7e0c7a614eca2). Costs here are sums on unordered edges. Every half has mass exactly 1/2. A homomorphism onto a quotient preserves mass and gives an upper bound on the minimum in the physical graph; complete blow-ups attain the actual quotient minimum. 

## Removing the hypothesis about isolated vertices

Suppose only the outer diagonal A0–B0 is active, its side mass T is 1/6, and X1–X2 contains an edge. Set J=t1+t2, with t1,t2>0. If 2J<T+min(t1,t2), the structure below is forced. In particular this applies throughout s=T+J≤1/4. The argument also applies at other J if the total isolated mass across A0 and B0 is at least J. All statements concern vertices of positive mass.

Write a,b for the isolated masses on the A0,B0 sides. For every diagonal edge, the two outer diagonal degrees sum to at least x0=2T−J, since its endpoints need the remaining mass in two disjoint X0 neighborhoods. Individual active diagonal degrees are at least T−J, and a+b≤J. The opposite X1–X2 pair has deficit bound zero at T=1/6. Indeed, if u∈X1 misses d_u mass from X2 and v∈X2 misses d_v from X1, the two X0 neighborhoods on an edge uv have masses at least T−t1+d_u and T−t2+d_v, whose sum cannot exceed x0. Thus d_u=d_v=0, X1–X2 is complete, and its two X0 neighborhoods partition X0. Write X1 mass T−t2 and X2 mass T−t1. A vertex in the first neighborhood needs at least T+t2 from A0∪B0, and one in the second needs T+t1.

If c∈X0 had nonisolated neighbors on both outside sides, each of its two outside neighbor sets would fit into the mass missed by a nonisolated vertex of the other side, at most J each. Its required outside degree is strictly greater than 2J. Hence c has a side on which all its neighbors are isolated. This side contributes at least the applicable t1 or t2. Both active sides meet some X0, since each nonisolated outer vertex needs at least x0−T=T−J>0 from X0. This forces both a,b≥min(t1,t2). A vertex in the higher-threshold X0 column forces one of a,b≥max(t1,t2). Consequently a+b≥J and therefore a+b=J.

Every active pair now achieves equality in its two outer degree bounds T−b and T−a. The two nonisolated outer parts are complete to one another, and their X0 neighborhoods partition X0 into two rows of masses T−a and T−b. The two internal columns have masses T−t1 (sees X1) and T−t2 (sees X2). A positive cell of the row adjacent to active A0 needs b≥t2 in its first column or b≥t1 in its second; the B0 row needs a≥t2 or a≥t1. These inequalities follow even in an incomplete host by taking the maximum remaining allowed neighbor mass.

If t1=t2=e, both nonempty rows require a=b=e, giving exactly the two-scale 14-site template. If t1>t2 (exchange indices otherwise), both rows need at least t2 and the higher column needs at least t1. Thus {a,b}={t1,t2}. Suppose b=t1. Its eligible row has mass T−a=T−t2, equal to the entire higher-threshold column; the other row cannot meet that column. Only two opposite intersection cells survive. The resulting twelve-site complete target is the Chvátal graph; the other ordering gives its isomorphic partner. If X1–X2 is empty under s≤1/4, the separate independent-side construction gives at most 1/72.

## Exact two-scale law

Put p=1/6−e. Label the four main sites 0–3, the four quadrant sites 4–7 and the six outer sites 8–13 as in the original 32-edge template. Their weights are (p,p,p,p,z,p−z,p−z,z,e,e,e,e,e,e). For 0≤z≤p its true fractional minimum equals

    min { p min(z,p−z)+2pe, max(p,e)/6 }.

It reaches 1/54 only at p=1/9, e=z=1/18. At either endpoint z=0 or p it reduces to 2pe, attaining 1/72 at p=e=1/12. The endpoint models are the Chvátal graphs identified in commit 4f737f4487b3afda64dbae88254a470d7c23da57.

To check the formula, scale all weights by 6, write P=6p,Z=6z and use the checked graph automorphism exchanging Z with P−Z. Every weight is affine on 0≤Z≤P/2, 0≤P≤1. The half has mass 3 and the two candidate costs in these units are 2P(1−P)+PZ and max(P,1−P). An exchange of mass between any two fractional sites is affine in the exchange amount on a nonedge and concave on an edge. Minimizing to an endpoint reduces the number of fractional sites. This leaves only a full set and one possible pivot. For the first polynomial, fill mask 857, then pivot 10; for the linear pieces respectively fill 2319 and pivot 9 on P≤1/2, or 2311 and pivot 3 on P≥1/2. These three direct halves are feasible on their entire domains.

The lower calculation checks all 114,688 full-set/pivot assignments. Each pivot gives two linear feasibility inequalities and an exact quadratic actual energy on their polygon. For 13,644 feasible policy/side rows the cost is at least the quadratic target throughout, for 56 it is at least the linear target throughout, and on the other 137,508 both inequalities hold. This proves the pointwise minimum formula. The first term alone is at most 1/54 by completing a square, with the equality conditions just given; at those parameters the second term is also 1/54.

## Exact regular Chvátal law and proper supports

Compress the surviving graph to the increasing old indices (0,1,2,3,5,6,8,9,10,11,12,13). The resulting twelve-site template is 4-regular. If each of its physical weighted degrees is at least 1/3, their unweighted sum is precisely 4, so all equal 1/3. This applies to every full-support weighting in the minimum-degree setting. After the same scale factor 6, the neighbor sums are 2 and the parameter plane consists exactly of

    (1−y,1−x,1−y,1−x,1−y,1−x,y,x,y,x,x,y),    0≤x,y≤1.

The adjacency matrix has rank 10, with free coordinates 10 and 11. Eight explicit graph automorphisms permit independent complements and exchange of x,y. Set a=max(min(x,1−x),min(y,1−y)) and b=min(min(x,1−x),min(y,1−y)). The exact minimum is

    (a+b)(1−b)/36.

The single half with full-mask 489 and pivot 9 of scaled mass a−b attains the formula on 0≤b≤a≤1/2. An independent exact run checks all 16,710 feasible endpoint policies against this one polynomial. Increasing a to 1/2 and maximizing (1/2+b)(1−b) gives the sharp 1/64, attained at a=1/2,b=1/4 up to these symmetries. The corresponding 24-vertex 8-regular triangle-free blow-up has 2,704,156 ordinary 12-subsets. Exactly 16, in eight twin-count profiles, attain the minimum nine edges.

For a proper support, the original degree hypothesis may say nothing about the deleted vertex. Separate explicit maps cover every single deletion and restrict to smaller supports. Deleting site 2,3,8 or 10 maps to the eleven-vertex Andrásfai graph; every other deletion maps to the original unrestricted 13-vertex Vega host. The replay checks every surviving source edge under each mapping. Combining these with the already established sparse-half theorems for the two targets yields 1/50 for arbitrary weights on every proper Chvátal support. The sharper 1/64 bound above is for the regular plane.

## Replaying the lower inequalities

Run `python verify_two_scale_minimum.py` and `python verify_chvatal_regular.py` in this directory. The scripts use only the standard library. Values are interpolated from six integer evaluations of the literal edge sum. To test a quadratic on its polygon, the scripts enumerate exact intersections of the linear boundary lines, check all vertices, check each segment's internal one-variable minimum if present, and check the sole interior stationary point when the Hessian is positive definite. If an interior minimizer has a singular positive-semidefinite Hessian, the quadratic is constant along a nonzero line through that point to the boundary. An indefinite Hessian cannot support an interior minimum. A segment or point is covered by the boundary tests. This argument includes all equality faces and zero capacities. The two receipts bind every enumerated feasible polynomial and the signed result to a SHA-256 stream digest.
