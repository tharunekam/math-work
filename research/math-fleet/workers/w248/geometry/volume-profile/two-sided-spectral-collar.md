# A two-sided collar test gives a uniform normalized perimeter bound 0.430

On every principal modular surface used for MO 515077, if a region has area fraction p and perimeter P and the full surface has area A, then

    P ≥ 0.430 A p(1−p).

This strengthens the circle-average coefficient 0.407. The proof below uses the ordinary scalar spectral gap λ=975/4096, a two-sided test function near a minimizer, and the previous 0.407 lower bound. It applies to the finite-area surfaces with cusps, with the bottom of the nonconstant spectrum in the Poincaré inequality. The accompanying integer verifier encloses the test-function integrals and the entire area-fraction interval. The discrete corner-transfer paper applies this improvement to the actual signed Cayley spheres.

## Take a minimizer of the normalized perimeter

Fix one surface. Suppose some region has P/[A p(1−p)]<0.430 and let β be the infimum. By passing to complements choose p≤1/2. The circle comparison in circle-average-and-logarithmic-radius.md gives β≥0.407. This infimum is attained at a nonzero p by a fixed-area isoperimetric minimizer. Here are the compactness details in the noncompact case. At fixed area the finite-area hyperbolic isoperimetric theorem gives a smooth minimizing boundary consisting of embedded constant-curvature curves. On a cusped hyperbolic surface the same theorem identifies the minimum perimeter with the area for areas less than π. Thus the quotient is at least one for a sequence with p→0. For a sequence with p bounded away from zero, compactness of finite-perimeter sets on compact exhaustions and the arbitrarily small area of the omitted cusp ends give a global L¹ limit; lower semicontinuity gives a minimizer. Equivalently one may use continuity of the fixed-area isoperimetric profile on the interior interval. The first variation of the normalized quotient gives constant outward length derivative per added area

    k=β(1−2p),       0≤k≤0.430.

At p=1/2 the same variation is valid because the functional is symmetric and smooth across 1/2. Use the outward convention in which a circle enlarged by a positive distance has positive length derivative. The regularity and four constant-curvature boundary types on a finite-area hyperbolic surface are given by Adams–Morgan, *Isoperimetric curves on hyperbolic surfaces*, Proc. AMS 127 (1999), 1347–1356. See also Howards–Hutchings–Morgan, *The isoperimetric problem on surfaces*, Theorem 10.1. The spectral input for principal congruence subgroups and the circle lower bound are referenced in the companion circle-average paper.

[Adams–Morgan](https://doi.org/10.1090/S0002-9939-99-04778-4) · [Survey and hyperbolic isoperimetric theorem](https://users.wfu.edu/howards/papers/isoperimetricmonthly.pdf)

## Use the variance on both sides of the boundary

Put g(t)=(2−t)²/8 on 0≤t≤2 and g(t)=0 afterwards. At distance t from the minimizing boundary set f=1−g(t) inside and f=g(t) outside. It is continuous, bounded and in the energy domain, including in complete cusp ends. The inside normal Jacobian at distance t before its cut point is cosh t−k sinh t; the outside Jacobian is cosh t+k sinh t. This is the hyperbolic normal Jacobi equation with initial data 1,∓k. Integrating over the entire original boundary and allowing all t, even beyond cut points, gives upper bounds for integrals of nonnegative distance profiles. The cut locus has measure zero and the chamber Jacobians are positive since k<1.

Use L=∫g cosh, G=∫g sinh and E=∫(g')² cosh, with all integrals from 0 to 2. Here 2E=L identically. The normalized energy of f is at most (P/A)2E by summing both normal bounds. Its mean differs from p by the *difference* of the two nonnegative boundary-layer masses; each is at most (P/A)(L+kG). To lower-bound the variance, start with the square about p and then subtract the squared mean offset. On the inner side the loss relative to the indicator is 2(1−p)g−g², which is nonnegative. On the outer side the loss is 2p g−g², whose positive part suffices for an upper estimate. Set

    H(p,k) = ∫ [2(1−p)g−g²](cosh t−k sinh t)
                  + [2p g−g²]_+ (cosh t+k sinh t) dt.

Applying the spectral-gap Poincaré inequality to f now yields the necessary inequality

    λ ≤ β [ 2E + λ H(p,k) + λ β p(1−p)(L+kG)² ].

Indeed the normalized variance is at least p(1−p)−(P/A)H−(P/A)²(L+kG)², and P/A=βp(1−p). The subtraction of g² on the populated side, the positive-part switch on the other side, and the use of a difference for the mean are material to the constant. Replacing both integrals by a single absolute-value estimate loses it.

## An interval proof excludes every β between 0.407 and 0.430

For fixed p≤1/2, H(p,k) is nonincreasing in k: the inside coefficient is at least the outside positive part, pointwise. In each p-bin take k at its lower admissible endpoint for H, and its upper endpoint for the mean offset. Use β≤0.430 outside H. The program divides [0,2] into 8192 distance intervals and [0,1/2] into 4096 area intervals. All its bounds use outward-rounded integer arithmetic on the 10^12 grid. The finite positive exponential series through degree 26 plus twice its next term bounds exp(t) for 0≤t≤2. Taking reciprocals encloses sinh and cosh. Lower and upper Riemann sums bound ∫g cosh, ∫g² cosh and both sinh analogues on each suffix of the distance grid. For the outer positive part, locate the first grid endpoint with g≤2p_upper, and bound the one possible preceding cut cell separately by 3 times its width. The upper bounds for the right side of the displayed necessary inequality lie at least 0.000507323919 below λ throughout. This contradiction establishes β≥0.430 and hence the asserted normalized bound for all surface regions.
