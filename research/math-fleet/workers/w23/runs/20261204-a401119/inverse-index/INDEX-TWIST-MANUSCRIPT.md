# A global small-index obstruction for inverse twists in quadratic binary fields

**Ordinary proof; no Lean receipt for this result.** Let K=GF(q), q=2^m,
L=GF(q²), M=q+1, and N=q²−1. Suppose d>0 is a unit modulo N and
d≡−1 (mod q−1). Write s≡−d (mod M) and f(x)=x^d. Define

    k₊=M/gcd(s−1,M),    k₋=M/gcd(s+1,M).

**Theorem.** If either index k satisfies 1<k and q≥256k⁴, then
δ_L(f)≥6. At every nonzero derivative increment there are at least

    [q+1−(14k²−6k+2)√q−16k²]/(8k²)

distinct outputs attained by at least six inputs. In particular, if
q≥1024k⁴ the number of these outputs is at least q/(16k²).
No bound on the additive height, projective order, or coprime rational
height of s is assumed. For either sign, k=1 is exactly an ordinary
inverse rotation. Thus every other admissible normalized slope, including
both members of each reciprocal pair, must have **both**
(q+1)/gcd(s±1,q+1)>q^(1/4)/4.

## 1. Twist by a character, choose a base output

For the plus case let g=gcd(s−1,M) and k=M/g. As gcd(q−1,M)=1,
gcd(d+1,N)=(q−1)g. Consequently χ(x)=x^(d+1) on L* has image the subgroup
of order k of the norm-one torus U={u:u^(q+1)=1}, is trivial on K*,
and f(x)=χ(x)/x. Fix any η≠1 in its image. Then η is not in K, since
U∩K*={1}. Let c=1+η.

We seek x with χ(x)=1, χ(x+1)=η and a base output b=1/t. In this branch
the derivative condition f(x)+f(x+1)=1/t is exactly

    x²+(1+ct)x+t=0.                                               (1)

Require y∈K with y²+y=t. For t≠0, the two base inputs y,y+1 have
inverse derivative 1/t. Equation (1) then supplies x,x+1,x^q,x^q+1
with that same output: b∈K, so Frobenius gives the conjugate pair.
The two pairs are distinct from each other and the base pair. Indeed
x∈K would force χ(x+1)=1, and x^q=x+1 would force
χ(x+1)=χ(x)^q=1. It remains to construct simultaneous rational points
with the two specified character values.

## 2. A genus-five curve over K

Over an algebraic closure take the common function field of (1), its
conjugate

    x′²+(1+c^q t)x′+t=0,

and y²+y=t. This compositum has a K-model C: descend the first two
equations by exchanging their roots x and x′ under arithmetic Frobenius
(equivalently take restriction of scalars of (1) from L to K with t fixed).
A K-rational point of its regular affine part has x′=x^q and y,t∈K.

The first extension, after dividing x by 1+ct, is an Artin–Schreier
extension with right hand side t/(1+ct)². Put u=1+ct. Its class modulo
z²+z is (c⁻¹+c⁻¹ᐟ²)/u, which has a simple pole because c≠1.
The second class likewise has a single simple pole at t=1/c^q.
The third has only its simple pole at infinity. These three branch
points are distinct: c is nonzero and outside K. Every nonempty sum of
the classes still has a simple pole, so the three quadratic extensions
are independent and the smooth projective C is geometrically integral
of degree 8 over the t-line. At each of the three geometric branch
values the inertia has order 2, different exponent 2 and four points
above it. The Riemann–Hurwitz formula gives 2g(C)−2=−16+3·4·2=8.

## 3. Simultaneous Kummer cosets without a loss from constant-field twists

On C define w₀=x′/x and w₁=(x′+1)/(x+1). They are U-valued morphisms
on the open set where the entries are finite and nonzero: Frobenius
descent exchanges x and x′ and inverts each ratio. At a K-point they
are x^(q−1) and (x+1)^(q−1). Writing H=(d+1)/(q−1), the map u↦u^H
on U has image of size k and kernel U^k. Choose α∈U with α^H=η.
The equations

    v₀^k=w₀,     v₁^k=w₁/α,     v₀,v₁ in U

therefore impose exactly our two character values at a rational point.
This cover D is defined over K as the pullback of the k-power map of
the two-dimensional torus U×U. Concretely the descent sends each vᵢ
to its inverse when it exchanges x and x′, including the factor α,
whose conjugate is α⁻¹. Over the algebraic closure it is an ordinary
pair of Kummer radical extensions.

At t=0 all eight geometric choices x,x′,y∈{0,1} are unramified;
x or x+1 and their conjugates vanish simply when they vanish, by (1),
whose constant terms near these roots are t and ηt respectively.
At a point x=1,x′=0 the valuation vector of (w₀,w₁) is (1,−1).
At infinity x has two distinct places: a pole of order one on its own
quadratic curve and a finite value 1/c, distinct from 0 and 1. The two
places are seen by multiplying (1) by 1/t for the finite root and using
the sum 1+ct of the two roots for the other. The same holds for x′;
the y extension is ramified with index 2 there. Thus at a place with
x having a pole and x′ finite the valuation vector on C is (2,2).
These two vectors have determinant 4, prime to the odd integer k.
Hence w₀^i(w₁/α)^j can be a k-th power over the geometric function
field only if i≡j≡0 mod k. Kummer theory gives geometric degree k²
and, crucially, geometric connectedness of this specific twist D.

All geometric branching in D→C is tame. It occurs at exactly six
places: four over zero (x≠x′ and either value of y) and two over infinity
(the pole/finite choices differ). At each, the valuation vector has a
coordinate ±1 or ±2, so tame inertia has order k. All other zeros and
poles cancel in the ratios, and roots of local units over the geometric
residue field yield no ramification. Therefore

    2g(D)−2=k²[8+6(1−1/k)]=14k²−6k.

Hasse–Weil gives at least q+1−(14k²−6k+2)√q rational points. Discarding
every point over t=0,∞ removes at most 16k², since D→P¹ has degree 8k².
The two remaining geometric branch values t=1/c and 1/c^q are not
K-rational. The surviving points give the six inputs of §1. At most
8k² points give any one t; taking b=1/t proves the displayed multiplicity
bound. It is positive when √q≥16k². If √q≥32k² it is ≥q/(16k²),
using 14k²√q≤7q/16 and 16k²≤q/16. Scaling the input reduces any
other nonzero increment to one, scaling outputs bijectively.

For the minus case replace f by f^q. This preserves all derivative
fiber sizes by output Frobenius, keeps the same restriction to K,
and changes the circle slope from s to −s. The reciprocal exponent
also preserves global differential uniformity by swapping the graph
coordinates; arithmetically gcd(s^(-1)±1,M)=gcd(s±1,M).

## 4. A nonfixed reciprocal pair for infinitely many half-degrees

Take m=22+20r, r≥0. Then M≡5 mod25, g=M/5≡1 mod5. Set s=1+g.
Modulo g this is 1; modulo 5 it is 2. It is a unit and has k₊=5.
As g>2, s^(-1) is neither s nor −s modulo M (reduce modulo 5 or g).
The two corresponding normalized degree-2m exponents are therefore
different Frobenius orbits: preserving the residue −1 mod q−1 permits
only the two rotations by 1 and q, which act as ±1 on the circle.
The size condition already holds for m=22. Neither slope admits any
nontrivial reduced positive signed ratio a/b of height <g/2: reducing
sb≡±a (mod M) modulo g forces a=b (or rejects the opposite sign), hence
a=b=1 for a reduced fraction, and neither slope is ±1 modulo M. Thus
this infinite reciprocal-pair family is outside the earlier small
coprime-ratio exclusion, and neither member is reciprocal-fixed.

The bounded independent field replay uses exactly m=22. The base
modulus is X²²+X+1 (Rabin verified); the quadratic tower is
T²+T+X²¹, and Tr(X²¹)=1. It constructs a character-selected pair by
(1), then computes all six ordinary full powers without using the
derivative formula and directly repeats them for the reciprocal exponent.
For d=10555311626648 and d^(-1)=3518437208882, both sets give b=4113018.
Script 89bb996df30a72bc6f387f42552ce031a98705e4; field arithmetic
companion 20e99a94dbad64808dc076fbc1b8bb093b37e422; complete JSON
e8d88447e7881dea59bf0df4b2c8ce7b3adb2872 (SHA256
4915067d5a982d1da4607efa660f7458bb6e5b2d0ddf7c32222ab169ebbb21a6).

Standard background: [Kummer extensions, Stacks Project, §9.24](https://stacks.math.columbia.edu/tag/09I6);
J. Booher and B. Cais, [Artin–Schreier ramification and genus](https://msp.org/ant/2020/14-3/ant-v14-n3-p02-s.pdf);
K. Lauter, with an appendix by J.-P. Serre, [Weil bounds for curves](https://arxiv.org/abs/math/0104247).
The subgroup-index criterion leaves large indices open and does not classify all normalized slopes.
