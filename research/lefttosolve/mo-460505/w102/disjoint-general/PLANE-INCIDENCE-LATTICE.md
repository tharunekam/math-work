# Integral plane incidence and modular support bounds for three-point lines

**Scope.** These are unrestricted necessary conditions on the three-point-line branch of MO 460505. There is no translation, Bose, representability, or particular automorphism hypothesis. The exact existence question is still open.

Write v for the point count, m>9 for the plane count of points, s=(m-1)/2, n=s-1, t=(v-3)/(m-3), r=1+nt, and p=rt/s for the number of planes through a point. Here t>=s>=5. Use the integral line incidence result in ../constructions/incidence-lattice/INCIDENCE-LATTICE.md: in the ambient geometry and in every plane, the integral span of three-point line indicators is precisely the coordinate-sum-divisible-by-three lattice. The local version applies since each noncollinear triple of a plane generates that plane.

## 1. Smith restrictions on plane incidence

Let C be the point-by-plane zero-one incidence matrix, M its integral column span, G=Z^v/M, and H the image in G of the augmentation lattice A={z: sum z=0}. Then

    0 --> H --> G --> Z/m --> 0
    exponent(H) divides d=gcd(t-1,p-t).

Indeed every plane indicator has coordinate sum m, so the coordinate sum modulo m defines the asserted quotient; subtract a multiple of any plane indicator to reduce a vector of sum divisible by m to A. The point incidence Gram identity C C^T=(p-t)I+tJ gives full rational row rank, since p>t and the constant eigenvalue is mp. Thus G is finite.

Write U for the all-ones vector and 1_L for a line indicator. The planes on L partition the complement of L, so their indicator sum is U+(t-1)1_L. Therefore (t-1)(1_L-1_K)=0 in G for every pair of lines. The differences of line indicators generate A integrally: by the preceding line lattice theorem, any vector of sum zero is an integral combination of line indicators, whose coefficients sum to zero because each indicator has sum three. Subtracting any fixed line indicator from each term preserves that combination. Hence (t-1)H=0. Also the difference between the sums of the planes on two points x,y is (p-t)(e_x-e_y), by the exact Gram identity. Thus (p-t)H=0, proving the claimed exponent bound.

Consequences for any prime ell:
* If ell does not divide d, the ell-primary part of G is exactly cyclic of order the ell-part of m.
* If ell divides d but not m, the ell-primary part of G is killed by the ell-part of d.
* If ell divides both d and m, then it is killed by the ell-part of 3d.

For the last claim, ell divides t-1 and is coprime to s because m=2s+1. The equality sp=rt gives p=1 modulo ell. Summing all plane columns gives p U=0 in G, so U vanishes in the ell-primary component. The line pencil relation now kills (t-1)1_L there, for every L. The integral line lattice contains 3e_x, hence 3(t-1) kills all point generators in that component. Since p-t=(s-1)t(t-1)/s and s is prime to ell, the ell-adic valuation of p-t is at least that of t-1, so d and t-1 have the same ell-part. This proves the third claim. In particular, exponent(G) divides lcm(m,3d), with the extraneous factor 3 omitted whenever it occurs in neither m nor d.

If the ell-part of m attains the proved upper bound on the ell-primary exponent of G, the quotient onto the ell-part of Z/m splits: choose a preimage of a generator in the ell-primary component. Its order is exactly that of the generator, so its cyclic subgroup gives a section.

For an additional quantitative constraint, the square of the lattice index [Z^v:M] divides det(C C^T)=(p-t)^(v-1) mp. To see this, choose an integral basis matrix T of M and write C=TX with X integral. The determinant factors as det(T)^2 det(XX^T). This bounds the sum of the ell-adic Smith exponents by half the valuation of the displayed determinant.

## 2. Applications to the two active parameter families

At (v,m)=(133,13), (s,t,r,p)=(6,13,66,143), d=gcd(12,130)=2. The exact structure is

    G = Z/13 direct_sum (Z/2)^a,   0<=a<=66.

The direct sum follows from the coprime primary decomposition. The bound follows from the determinant, whose 2-valuation is 132. Thus every nontrivial modular plane relation is either a binary relation or a constant relation in characteristic 13; the latter has precisely dimension one. This imposes no particular value of a.

At (v,m)=(2187,27), (s,t,r,p)=(13,91,1093,7651), d=gcd(90,7560)=90. The bounds and splitting criterion give

    G = Z/27 direct_sum H,   exponent(H) divides 90.

The 3-primary bound is 27, so the quotient of order 27 splits there; it is trivial in the other primary components. Consequently every nonconstant prime-field plane-null labeling must have characteristic 2,3, or 5. The number of 5-primary cyclic factors is at most 1093 (the sharper integer bound is floor(2186/2)=1093), by the determinant valuation. These are necessary conditions, not full Smith classifications.

## 3. A lower bound for the support of modular plane-null labelings

Let F be any field of characteristic different from 3. Let f be a nonzero point labeling with sum zero on every plane. Put S={x:f(x)!=0} and w=|S|. Then

    w >= t+3,
    |S intersect Q| <= w-t+1 for every plane Q.

In fact every plane Q meeting S contains a line L whose f-sum is nonzero. Otherwise the local integral line lattice would force 3 f(x)=0 for every x in Q, contrary to characteristic different from 3 and nonempty support. Each of the t-1 other planes through L has f-sum zero and contains L with nonzero sum, so it contains a point of S outside L. These points are outside Q and mutually distinct, since the planes through L partition the complement of L. This proves the upper bound on |S intersect Q|.

A nonzero line sum also exists somewhere by the ambient line lattice, giving w>=t+1 directly from the t planes on that line and at least one support point on the line. In particular w>=4. Three support points lie in a plane (a collinear triple can be extended to a plane), so the upper bound for plane intersections gives w>=t+2.

Suppose equality w=t+2. Every plane then contains at most three support points. A line containing three support points would be in a plane Q with exactly those three, so its line sum would be zero; more directly, every plane on that line could contain no additional support points, contradicting w>3 since those planes partition the remaining points. Thus S contains no collinear triple. Every distinct triple of S generates a plane, with exactly those three support points. Its three f-values sum to zero. Comparing the equations for triples sharing two points shows that any two f-values on S agree (there are at least four support points). This common nonzero value is killed by three, a contradiction. Therefore w>=t+3.

At the active parameters the minimum support is at least 16 for 133 points and at least 94 for 2187 points, for any nonzero plane-null labeling of characteristic other than 3. The bound applies to all linear combinations in such a nullspace and hence is a genuine minimum-distance bound on the dual of the plane incidence code, not merely a bound on a chosen basis.

For a binary label the support size is even whenever p is odd, by summing all plane equations. For both active parameter sets p is odd. At minimum possible weight w=t+3, every plane intersection is therefore 0, 2, or 4. The four-point intersections are all distinct (two distinct planes have at most three common points). If a support pair lies on a line containing two support points, exactly (t+1)/2 of these four-point intersections contain that pair, by partitioning the other t+1 support points into the t planes on its line. If its line contains three support points, exactly t of them contain that pair, since each plane on the line must have four support points. This is an additional concrete combinatorial constraint on a prospective minimum-weight codeword.

The integral and support arguments are mathematical deductions from the earlier line-lattice theorem and exact incidence counts. No new Lean kernel acceptance is claimed. Neither a modular nullspace nor satisfaction of these necessary constraints constructs a witness.
