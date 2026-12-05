# A complete relative-subfield census for the reciprocal of every Gold monomial

Let K=GF(2^m), σ(x)=x^(2^i), g=gcd(i,m), Q=2^g, L=m/g and k=GF(Q). Set f(0)=0, f(x)=1/(xσ(x)) for x≠0 and D(x)=f(x+1)+f(x). Write e=2 if g is even, and e=0 otherwise. Then
```
# {x∈K : D(x)∈k}
 = Q + [2 divides L](Q²−Q) + [3 divides L](Q²+Q−e).
```
Every such input lives in one of the relative extensions of degrees one, two, or three. For every y∈k*, the number of strictly cubic inputs mapping to y is three times the number of irreducible cubics
```
X³+A X²+(A+1)X+1/y,         A∈k,
```
if 3 divides L, and zero otherwise. This determines subfield-target counts by calculations in relative degrees at most three even when L is large.

## Confinement to degree two or three

For a nonendpoint x put z=σ(x), T(x)=x²+x. The original derivative is (x+z+1)/(T(x)T(z)). Output zero requires σ(x)=x+1; this has exactly Q solutions if L is even and none if L is odd, by the image and trace of σ−1. Such points are quadratic over k. Endpoints 0,1 have value one.

For y≠0 in k let C=1/y. Then T(x)T(z)=C(x+z+1). Holding z fixed gives a quadratic in x with other root
```
w=x+1+C/T(z)=(x+1)(z+1)/(x+z+1).
```
Because σ fixes y, its next iterate σ(z) is either x or w. In the first case the orbit has degree at most two. In the other case the relation
```
x z + z w + w x + x + z + w + 1 = 0
```
is symmetric in all three variables. If σ²(x) differs from x, the three vertices are distinct. Applying σ to the rational formula for w and using the symmetric relation gives σ³(x)=x. In particular, every nonquadratic orbit is exactly cubic.

All quadratic inputs have D(x) in k: here σ acts either trivially or as the nontrivial conjugation, and the displayed rational derivative is symmetric in x and z. A cubic input has D(x) in k precisely when its first and second elementary symmetric functions satisfy s₂+s₁+1=0. In that case w(x+z+1)=(x+1)(z+1) gives D(x)=1/(xzw). The irreducible cubic description follows from its minimal polynomial. The two possible generators of the cubic Galois group interchange z and w and give the same result.

## Counting the cubic points

Over GF(Q³), decompose each x as a+v with a the relative trace of x in k and v of trace zero. The trace-zero plane has Q² elements. The symmetric condition becomes s₂(v)=a²+a+1. For v nonzero, write z=v^Q. The third conjugate is v+z, hence s₂(v)=v²+vz+z². If g is odd, GF(Q³) has no primitive cube root of unity and this form vanishes only at zero. If g is even, its nonzero zeros comprise the two Q−1 element eigensets v^Q/v=ω or ω². Indeed the two constants have norm one to k and each equation has Q−1 nonzero solutions; both eigensets have trace zero.

Scaling v by k* scales the quadratic form through every nonzero scalar because squaring permutes k*. The number per nonzero value is Q+1 for odd g and Q−1 for even g. There are zero or two exceptional a with a²+a+1=0 according as g is odd or even. Thus in both cases there are Q²+Q total x on the symmetric cubic condition. Exactly e of these are in k, giving Q²+Q−e strictly cubic inputs. The contributions from k, the strict quadratic extension and the strict cubic extension are disjoint.

## The complete value-one formula

For x outside {0,1}, D(x)=1 is equivalent to
```
(xz+x+1)(xz+z+1)=0.
```
Thus σ(x) is either M(x)=(x+1)/x or M⁻¹(x)=1/(x+1). The Möbius map M has order three. If 3 does not divide L, only fixed points of M in k are possible, giving precisely e nonendpoint roots. If 3 divides L, all roots lie in GF(Q³). On it σ is either the Q-power or its inverse. Each of the equations x^Q=M(x) and x^Q=M⁻¹(x) has exactly Q+1 distinct roots: clear denominators, use the degree Q+1, observe the derivative is nonzero at roots, then iterate the equation to obtain x^(Q³)=x. The two root sets meet in the e fixed points in k. Consequently
```
δ(1) = 2+e                           when 3 does not divide L,
δ(1) = 2+2(Q+1)−e                    when 3 divides L.
```
When L is odd and coprime to three, the entire k-output spectrum is that of the inverse-squared map on k. In particular no new inputs outside the subfield land in it.

## Application to the outstanding negative antipodal cubic family

Let now q=2^m with m odd, and consider exponent −(q+1+2^j) on GF(q²). By conjugating its output this is x^(2^j)/N(x)^(2^j+1), since −(q+1+2^j)≡q·2^j−(2^j+1)(q+1). The norm multiplier is invertible on GF(q)* because m is odd. The norm-ratio census gives exactly two extra original inputs above the ground-field output one, namely those of relative trace one with norm one. On the ground field the map is, up to a Frobenius, the reciprocal of the Gold power with σ index i≡j−1 modulo m (also for j=0). The target one is unchanged by Frobenius. Put g=gcd(j−1,m), taking gcd of the integer differences. Then the *full-field* derivative fibre above one has exactly
```
4                            if 3 does not divide m/g,
4+2(2^g+1)                  if 3 divides m/g.
```
Thus the latter indices are excluded in every odd half-degree in the indicated congruence class. Every even half-degree was already excluded for this entire signed exponent family by the norm-ratio theorem. This value-one computation alone leaves the odd case with 3 not dividing m/g open.

## Direct computation

The native verifier evaluates the actual power derivative using independently constructed discrete-log tables for each m=2 through 18, every 0≤i<m and every field input. It also checks every claimed strictly cubic input and output against its elementary symmetric data. For Q≤64 it counts irreducibles by independently evaluating every cubic in the pencil on k and comparing with the original cubic-input counts. Totals are 170 index pairs, 8,912,896 original derivative evaluations, 525,946 ground targets and 11,604 strict cubic values. Compile check.cpp with a C++17 compiler and supply inputs.txt on standard input.
