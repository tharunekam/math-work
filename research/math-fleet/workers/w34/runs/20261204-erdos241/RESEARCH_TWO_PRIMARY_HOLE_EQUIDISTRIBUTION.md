# Order-two and order-four characters of a nearly perfect signed packing

Let A be a finite B3 set of size m in a finite abelian group G. Repeated
summands are allowed in the B3 condition. Put S=A+A−A, H=G∖S, h=|H|,
Fχ=Σ_{a∈A}χ(a), Wχ=Σ_{g∈H}χ(g), Qχ=|Fχ|², and c=2m−2. The characters
are complex with multiplicative values. For all nonprincipal χ the exact
signed-triple ledger gives

    Fχ(Qχ−c) + F_{2χ} conjugate(Fχ) = −2Wχ.                          (1)

Here 2χ denotes the pointwise square. The character transform follows
from the finite B3 identity g=2·1_S−1_{2a−b}+(2m−2)·1_A, in which the
doubled signed image is injectively parametrized by A². This note studies
finite groups and the integer h. The interval conjecture remains open.

## Order two and equidistribution of the holes

For an order-two character write u=Fχ and w=Wχ. Its values are ±1, so
u,w∈ℤ, |w|≤h, u≡m (mod 2), and F_{2χ}=m. Equation (1) becomes

    u(u²−m+2) = −2w.                                                  (2)

The factor u²−m+2 is even since u≡m (mod 2). If w≠0, this factor has
absolute value at least two and at most 2h, whence |u|≤h. In particular
m−2≤h²+2h. Therefore, under

    h²+2h < m−2,                                                     (3)

all nonprincipal characters killed by two have Wχ=0. For all of them
either Fχ=0 or Fχ²=m−2. The Fourier coefficients on G/2G of the number
of holes in each coset are exactly these Wχ and the principal value h.
Finite Fourier inversion gives precisely h/|G/2G| holes in every coset.
In particular |G/2G| divides h. If m−2 is not a square, the same argument
applied to Fχ gives m/|G/2G| labels of A in each of these cosets.

Contrapositively, if |G/2G| fails to divide h then

    h ≥ sqrt(m−1)−1                                            (4)

for m≥2. For fixed positive h and m→∞ the rank of the elementary
2-quotient is eventually at most log₂ h. If h=0, divisibility by the
quotient size gives no bound on the rank.

## Equidistribution modulo four

Assume (3) and the additional strict inequality

    2m−2 − 2h² − sqrt(m−2) > 2h.                                     (5)

For χ of exact order four, κ=F_{2χ} equals zero or an integer whose
square is m−2. Write Fχ=a+ib and Wχ=s+iv with integral components, and
Q=a²+b². The real and imaginary parts of (1) are

    a(Q−c+κ)=−2s,       b(Q−c−κ)=−2v.                                (6)

Both Q−c±κ are even, since Q≡a+b≡m≡κ (mod 2) and c is even.
If |a|,|b|≤h, (5) shows |Q−c±κ|>2h. Since |s|,|v|≤h, (6) forces
a=b=0. Otherwise exchange the two component equations if necessary.
Suppose |a|>h. Evenness of the integer factor in (6) gives Q−c+κ=0 and s=0. If κ=0,
the second equation already gives v=0. For κ≠0, (3) implies |κ|>h,
and the second equation implies |b|≤h/|κ|<1, so b=v=0. The argument
with |b|>h is the same with κ negated. Hence Wχ=0 on every nonprincipal
character killed by four. Fourier inversion on G/4G gives exactly
h/|G/4G| holes in every coset. In particular |G/4G| divides h. Both
conditions hold eventually for any sequence with h=o(√m).

For odd m in a group admitting a character of order four, (3) and (5)
cannot hold simultaneously. Indeed parity gives a+b and κ both odd in
(6). Since Wχ=W_{2χ}=0, one of a,b vanishes, κ²=m−2 and the nonzero
component Y satisfies Y²=2κ²+2±κ. This implies (4κ±1)²−8Y²=−15.
Modulo 3 both integer squares must vanish; modulo 9 that is impossible.
This is the exact local obstruction from the earlier order-four character proof
applied at the two characters where the hole transform vanishes. It
follows that along such odd-cardinality sets with m→∞,

    liminf h/√m ≥ 1.

In fact on any subsequence with h/√m≤1−η for fixed η>0, both strict
conditions eventually hold. This applies without hypotheses on other
prime divisors or ranks of G.

## A half-linear obstruction on a positive-density family of cardinalities

Suppose G has even order and m≥3 is odd. The finite dual has a nonprincipal
order-two character. For any such character k=|Fχ| is odd and k≥1, so

    2h ≥ min_{1≤k≤m, k odd} k·|k²−m+2|.                              (7)

For any even e≥2 and any odd m in the inclusive interval

    e²−e+3 ≤ m ≤ e²+e+3,                                             (8)

the minimum is exactly m−3. Consequently h≥(m−3)/2. In particular this
applies at m=e²+1. To verify the full interval, write m=e²+1+s with
2−e≤s≤e+2. Then (e−1)²≤m−2≤(e+1)². On [1,e−1] the function
k(m−2−k²) is concave and attains its minimum at an endpoint. The value
at 1 is m−3. The value at e−1 exceeds m−3 by (e−2)(e−2+s). On
[e+1,∞) the function k(k²−m+2) is increasing and its initial value
exceeds m−3 by (e+2)(e+2−s). Both excesses are nonnegative by (8), and
there is no odd integer between e−1 and e+1.

The intervals (8) for successive even e are disjoint and contain e+1 odd
integers apiece. Summing for e=2,4,…,2E gives E²+2E odd cardinalities
up to 4E²+O(E). The unfinished final interval changes that count by O(E).
Thus this family has natural density 1/4 in the positive integers and
relative density 1/2 among the odd ones. These are sufficient
cardinalities; the statement concerns the sharp minimum in (7), and
does not assert that any B3 set attains equality in the hole bound.

## An arithmetic finiteness consequence of the exact support size

The elementary signed-fiber count gives

    2|G| = m³−m²+2m+2h.                                               (9)

For any fixed h≥0 and any fixed squarefree integer d≥1 there are only
finitely many cardinalities m for which (9) can hold with |G|=d y².
Indeed put D=2d, X=Dm and Y=D²y. Then

    Y² = X³−D X²+2D² X+2hD³.

The resulting integral cubic is squarefree. The original cubic
T³−T²+2T+2h has derivative 3T²−2T+2, which is strictly positive on ℝ.
A repeated nonreal root would give two distinct repeated conjugate roots
of a real polynomial of degree three. Thus its discriminant is nonzero,
and scaling preserves this property. Siegel's finiteness theorem for
integral points on a nonsingular elliptic curve now proves the claim.

In particular h→∞ along any sequence m→∞ with bounded squarefree kernels
of |G|, by passage to a subsequence with fixed h and d. Fixed finite
prime support of |G|, and in particular any sequence of 2-groups, satisfy
this hypothesis. The argument gives no numerical rate. C. L. Siegel,
“Über einige Anwendungen diophantischer Approximationen” (1929), English
translation *On Some Applications of Diophantine Approximations*,
https://doi.org/10.1007/978-88-7642-520-2. A modern proof is in
J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
Chapter IX, https://doi.org/10.1007/978-0-387-09494-6_IX.
