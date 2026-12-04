# Distance bounds in CM windows with arbitrary archimedean radii and ideal class

Let K be a CM number field of degree N, with one fixed physical complex
embedding. Let I be any nonzero fractional O_K-ideal. Give each complex
embedding sigma a positive radius R_sigma, the same on a conjugate pair.
Let A and B be any two n-point subsets of I satisfying

    |sigma(x)| <= R_sigma   for every x in A union B and every sigma.

Write N(I) for the positive absolute ideal norm, including its usual
multiplicative extension to fractional ideals. Set

    mu = N(I)^(1/N),
    Rbar = (product_sigma R_sigma)^(1/N),
    r = Rbar/mu.

If r<sqrt(1+2 sqrt(21)/3), the actual Euclidean cross-distance
cardinality in the physical plane satisfies |D(A,B)|>=c_r n for
a constant independent of the field, ideal class, number of embeddings,
and all individual aspect ratios. At r=2 the explicit conclusions are

    |D(A,B)| >= max(1,(n-2)/4092) >= n/8184,       n>=1.              (1)

The proof is finite. In particular R_sigma may be very large at some
places and very small at others. The same result applies to a common
translate of such masks after shifting back to I.

## The interval determinant with a fractional-ideal scale

For any nonzero z in a fractional ideal J, the integral ideal
(z) J^(-1) has absolute norm at least one. Therefore

    GM_sigma |sigma(z)| = |N_(K/Q) z|^(1/N) >= N(J)^(1/N).           (2)

All geometric means below take every embedding of K with multiplicity.
Put J=I bar(I). Its absolute norm is N(I)^2, so the right side of (2)
is mu^2 for z in J.

For distinct totally real alpha_1,...,alpha_m in J lying, at each
embedding sigma, in an interval of length L_sigma, the determinant
V=product_(i<j)(alpha_j-alpha_i) is a nonzero member of J^(m(m-1)/2).
Hence GM |sigma(V)|>=mu^(m(m-1)). At each embedding the ordinary
Chebyshev-column Vandermonde bound gives

    |sigma(V)| <= m^(m/2) 2^(m-1) (L_sigma/4)^(m(m-1)/2).

Indeed use the constant column 1 and the monic degree-j Chebyshev
polynomial of the interval, of sup norm 2(L_sigma/4)^j, in place of
the monomial columns. Hadamard's inequality yields the displayed
determinant estimate. Combining it with (2) gives

    GM L_sigma >= 4 mu^2 exp(-log(m)/(m-1)-2 log(2)/m).              (3)

## A dimension-free upper bound on these geometric interval lengths

Choose a nonzero b in B with beta=b bar(b). For one squared-distance
value delta=(a-b)(bar(a)-bar(b)), take representatives a_i at distinct
origin radii alpha_i=a_i bar(a_i). All alpha_i, beta and delta belong
to J, with real conjugates. Physical equalities give field equalities
since the chosen embedding is injective.

Suppose delta!=beta and there are at least two distinct alpha_i. Write
t=delta-beta, u_sigma=sqrt(sigma(delta)), v_sigma=sqrt(sigma(beta)).
All these square roots are of nonnegative reals by the CM conjugation
property. The triangle inequality gives the common enclosing interval

    (u_sigma-v_sigma)^2 <= sigma(alpha_i) <= R_sigma^2.

Its length L_sigma is positive because the alpha_i remain distinct
at every embedding. Let y_sigma=|sigma(t)|/R_sigma^2. As
min(u_sigma,v_sigma)<=R_sigma, solving the difference of squares gives

    L_sigma <= R_sigma^2 psi(y_sigma),
    psi(y) = 1-(sqrt(1+y)-1)^2 = 2 sqrt(1+y)-1-y.

The function psi is decreasing and concave on [0,infinity), and
psi(y_sigma)>0 because L_sigma>0. Thus every y_sigma<3; the average
and geometric mean are in the interval where psi is positive.

Equation (2) shows GM y_sigma>=mu^2/Rbar^2. Applying AM--GM to psi,
Jensen to its arithmetic mean, and monotonicity in succession yields

    GM L_sigma
      <= Rbar^2 GM psi(y_sigma)
      <= Rbar^2 AM psi(y_sigma)
      <= Rbar^2 psi(AM y_sigma)
      <= Rbar^2 psi(mu^2/Rbar^2).                                    (4)

Dividing (3)--(4) by mu^2 gives the required scalar obstruction:

    4 exp(-log(m)/(m-1)-2 log(2)/m)
        <= r^2 psi(1/r^2) = 2r sqrt(r^2+1)-r^2-1.                   (5)

Its left side tends to four. The right side is less than four exactly
when 3r^4-6r^2-25<0, namely r<sqrt(1+2 sqrt(21)/3).
Fix m_r>=2 making (5) impossible. Every delta!=beta has at most
m_r-1 distinct origin radii, each contributing at most two points:
two circles of different centers meet in at most two points.

The remaining circle for one nonzero pin is delta=beta and passes
through the origin. For n>=3 choose two distinct nonzero pins in B.
Their exceptional circles intersect in at most two points, so for
one pin at least (n-2)/2 members of A are outside that circle. This
gives |D|>=(n-2)/(4(m_r-1)); for n<=3 use |D|>=1. At r=2 take
m_r=1024. The left side of (5) then exceeds 4-48/1023, whereas its
right side is 4-(sqrt(5)-2)^2<4-9/169<4-48/1023. This proves (1).

Multiplying I by any nonzero x in K, both masks by x, and their radii
by |sigma(x)| preserves r. In the physical plane this multiplies all
distances by the same positive scalar. Thus the ideal normalization
is also invariant under changing the representative of an ideal class.

## A further isotropic integral refinement

For I=O_K and common radius R, one can use the individual pin's mean
squared radius. For 4<=R^2=4+epsilon<5 let beta!=4. The nonzero
algebraic integer beta-4 has mean absolute conjugate >=1. Since
|sigma(beta)-4|<=4-sigma(beta)+2epsilon at every place,

    AM_sigma sigma(beta) <= 3+2epsilon.

Define H(B,y)=(sqrt(B+y)-sqrt(B))^2 for B,y>=0. This is jointly
convex since H(B,y)=2B+y-2 sqrt(B(B+y)) and the geometric mean of
two nonnegative variables is concave. It decreases in B and increases
in y. We have (u-v)^2>=H(sigma(beta),|sigma(t)|); the smaller of
u,v is at most v. When t!=0, the mean of |sigma(t)| is at least one.
Jensen therefore improves the deficit in (4), in the isotropic case,
to

    GM L_sigma <= 4+epsilon-H(3+2epsilon,1).

This is less than four provided 7epsilon^2+14epsilon-1<0. Hence the
linear actual-palette conclusion extends in the common integral
window to

    R < sqrt(3+2 sqrt(14)/7) = 2.017... .

It remains to justify having two pins with beta!=4 and b!=0. If there
are at least two, the previous argument applies. Otherwise at least
n-2 members of B are on the origin circle of radius 2, since there
is at most one zero. Pin any nonzero point of A, when n>=2, to get
at least (n-2)/2 distinct distances by the two-circle intersection
bound. The finitely many small n are immediate.

The common-place refinement uses the particular field element 4 near
the upper squared radius and therefore has the isotropic integral
hypothesis just stated. Formula (5) gives the independent arbitrary
ideal and arbitrary-aspect result. Both conclusions concern actual
distance sets in the displayed families. This ordinary proof extends
blob 4fd61142ee906f5a8b0242e352e7f2d5807ab453.
