# Eighteen sites and nine distances

Assume that an eighteen-site planar set A has nine distances, and at most one is realized by at most 18 unordered pairs. The diameter is such a distance by the planar diameter graph bound. The elementary count 153=8·19+1 then forces one diameter pair ab and exactly 19 pairs for each other distance, including the second-largest distance r.

## Activity and convexity

For any finite planar set of N points with a truly unique diameter pair and a second-largest distance r, its number of r-pairs is at most N+1. Here is the part of the proof used. Normalize r=1, a=0 and b=(D,0), D>1. The d unit neighbors of a have polar angles with cos θ≥D/2>1/2. All these angles lie in an interval of length <2π/3. Their extreme members u,v are within 1 of each other; their angular separation is therefore ≤π/3. If d≥2, write each of the d−2 inner neighbors w on the open smaller arc as w=λu+μv with λ,μ>0 and λ+μ>1. Every point x other than a satisfies |x−u|,|x−v|≤1, since neither pair is ab. Thus 2x·u,2x·v≥|x|², and |x−w|²≤1−(λ+μ−1)|x|²<1. Each such w has just the one unit contact a. Removing a and these d−2 points leaves ≤N−d+1 unit pairs by the ordinary diameter graph bound, giving at most N+1 unit pairs in all. For d≤1, deleting a already gives the stronger upper bound N. If no unit pair remains after the deletions its contribution is zero. This argument uses uniqueness of the largest pair, not just the assertion that it is rare.

Now any x in C=A−{a,b} without an r-neighbor could be deleted while preserving all 19 r-pairs, the unique diameter, and the strictly smaller second distance r. Applying the preceding bound to these 17 sites gives ≤18, a contradiction. Thus every x∈C has an r-neighbor y in A. The closed disk centered at y of radius r contains all of C. Its tangent through x strictly exposes x in C. All sixteen points of C are in strictly convex position, and use at most eight distances since ab is gone.

Altman's lower bound for a convex 16-gon gives at least eight distances, and P. Fishburn's Theorem 2 for even n≥8, Computational Geometry 5 (1995), pp.65–93, DOI 10.1016/0925-7721(94)00020-v, classifies the equality cases as the regular 16-gon and the regular 17-gon with one vertex deleted. This application is to the strictly convex sixteen-point set with exactly eight distances. These eight are every non-diameter distance of A.

In the regular 16-gon case, r is its diameter and occurs just eight times in C. Each noncentral external site adds at most two r-pairs with the circle; a circumcenter adds none. The pair ab is longer. Hence there are at most twelve r-pairs, contradicting nineteen.

## Two moments for the deleted regular vertex

In the other case set the circumradius to 1 with missing vertex (1,0). The center is impossible as an additional site, because a unit chord of a unit regular polygon requires a 60° central angle and 6 does not divide 17. If p is a noncentral additional site, each distance to C occurs at most twice by intersection of two circles. Sixteen spokes in an eight-length palette require every available length exactly twice. This is precisely the squared-distance multiset of the missing vertex.

Write p=(x,y), t=x²+y². On the whole regular 17-gon the first Fourier harmonic sums to zero and the second also sums to zero. Consequently on the remaining 16 points, the sum of the vectors is (−1,0) and the sum of the squared scalar products with p is 17t/2−x². The two identities follow directly from the geometric series in a primitive 17th root of unity, whose square is also nontrivial. Summing d(p,w)² and d(p,w)⁴ and equating both to their values at (1,0) yields

    8t+x = 9
    16(1+t)²+4(1+t)x+34t−4x² = 102.

Substituting x=9−8t gives −34(t−1)(8t−11)=0. The second root forces x=−2 and violates x²≤t. Thus t=1, x=1 and y=0. Both additional points a,b would be the same missing vertex. This contradiction excludes the nine-distance, at-most-one-rare-color case without any hypothesis on collinearities or local degrees.

The activity idea and the classification reduction are independently recorded in plasma-ai/erdos 5c555a89c6305fa110d3280c5e3561bfaff946da, wiki/research/erdos_132/unique_diameter_obstruction.md. The reflection-free two-moment elimination above has a standalone formal proof in RegularSeventeenMoments.lean (00cd4facd8b91fd9063335742d025c82aae8ea7d). Its order-field theorem and ring intermediate passed stock Lean 4.33.1; receipt a2356884add95ec9e9491c85bc992351f7780ba7. The convex classification and geometric bridge are cited results rather than native declarations in this file.

Together with the sparse-twelve-seven theorem and the earlier physical reductions handling ≤8 distances, this closes finite order eighteen. Ten or more realized lengths already force two rare ones by the pair budget.
