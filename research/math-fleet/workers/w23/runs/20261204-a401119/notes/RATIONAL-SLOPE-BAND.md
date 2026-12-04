# An effective exclusion for small rational slopes of inverse-normalized binary power maps

**Status: ordinary research proof; not a Lean checker receipt or a complete classification.**

Let K=GF(q), q=2^m for m≥1, L=GF(q²). Let d>0 satisfy
d≡−1 mod(q−1) and d≡−s mod(q+1). Suppose there are coprime positive odd
integers a>b with a≡±sb mod(q+1), and put

    D=(a+b)/2,  E=(a−b)/2,  N=the odd member of {D,E}.

If N≥5, 2N>D and q≥1024D⁴, then there are six distinct X∈L with
(X+1)^d+X^d equal to the same nonzero field element. Thus δ(d)≥6.

In particular, take b=1 and a=s for **every odd integer s≥9**. The larger
index is D=(s+1)/2, and N=D or D−1, so all the hypotheses on N hold
automatically. This necessary exclusion applies even to slopes growing with
q within the displayed bound. The more general ratios include classes for which
neither s nor its inverse has a small unsigned representative. Whenever d is
a unit, its inverse exponent has the same differential uniformity, since
interchanging the coordinates of the graph transposes the differential
table. The theorem permits any m. It does not classify unrestricted growing
slopes, establish a small-q exception list, or assume all these powers are units.

## 1. From circle pairs to one polynomial collision

Write H={h∈K*: Tr_K/GF(2)(1/h)=1}. The map w↦w+w⁻¹ gives a bijection
from the nonidentity elements of μ_(q+1)⊂L*, modulo w∼w⁻¹, onto H:
W²+hW+1 is irreducible exactly when Tr(1/h²)=Tr(1/h)=1. Its two roots
are exchanged by q-Frobenius, hence are reciprocal. Let D_i be the Dickson
polynomial defined by D_0=0, D_1=X and D_(i+1)=XD_i+D_(i−1), so
D_i(w+w⁻¹)=w^i+w⁻ⁱ. Since gcd(a,b)=1 and a≡±sb mod(q+1), b is coprime
to q+1. Thus w↦w^b gives a permutation of this quotient, and D_b is
injective, with values in H, on H.

Put P=D_D+D_E (subscripts on the right denote Dickson indices). For h∈H
choose w above it, set W=w^b, H'=D_b(h) and X=W⁻¹/H'. Then X+1=W/H'
and X^q=X+1. As d≡−1 on K* and bd≡±a on the circle, the derivative is

    H'D_a(h)=D_b(h)D_a(h)=D_(a+b)(h)+D_(a−b)(h)=P(h)².

The unordered input pair determines H' because X(X+1)=1/H'². Therefore
two distinct h,k∈H with P(h)=P(k)=Y≠0 give four distinct nonbase
inputs. If in addition Tr(1/Y)=0, then Tr(1/Y²)=0. Solve z²+z=1/Y²
in K; z,z+1 are neither 0 nor 1 and give ordinary inverse derivative
1/[z(z+1)]=Y². These two base inputs are distinct from the four nonbase
ones. It is enough to produce precisely the three trace tests at a
nonzero collision of P.

## 2. Absolute irreducibility of the off-diagonal collision curve

This is the key point; a generic appeal to point counts would not suffice.
Work over an algebraic closure of GF(2). The indices D,E have opposite
parity and gcd(D,E)=1, since a,b are coprime odd integers. Let M₀ denote
the even member, so P=D_N+D_(M₀). The polynomial has degree D. Its
derivative has degree N−1 since D_(M₀) is a square and D_N is monic
of odd degree N.

For each nontrivial N-th root of unity ζ put α=ζ+ζ⁻¹. The (N−1)/2 such
values modulo ζ↔ζ⁻¹ are distinct. The local parameter z=ζ(1+t) in the
circle parametrization gives z+z⁻¹ an invertible linear term at α
(ζ²≠1). The odd-index term z^N+z^(-N) vanishes with leading term t²:
writing A=(1+t)^N gives A+A⁻¹=(A+1)²/A and A+1=t+O(t²).
The even-index term has value β=ζ^(M₀)+ζ^(-M₀), and its coefficient of
t² is εβ, where ε∈{0,1} is M₀/2 modulo 2. Its linear term is zero.
Thus α is critical with critical value β, and

    P(z+z⁻¹) = β+(1+εβ)t²+O(t³).

All the β are nonzero and distinct: the M₀-th power permutes μ_N.
These are all critical points, each a double root of P': the derivative
in characteristic two has only even powers, and its degree is N−1.
If 1+εβ≠0, the local ramification index of P at α is exactly 2.
The only possible exception is the single point with β=1. There its
index is 3: the quadratic term vanishes, while the derivative has order
exactly 2, forcing a nonzero cubic term in the local expansion.
At least one ordinary index-two critical point exists since N≥5.
In particular all finite ramification indices are ≤3, there is only
one ramified point above each finite branch value, and 0 is never a
critical value. P(0)=0 and all D roots of P are simple.

We now prove geometric indecomposability. If P=A∘B with both factors
nonlinear, both are separable since P'≠0. Suppose A' has a root y.
Every point over y under B is then a critical point of P with the
same critical value A(y). As all critical values are distinct,
B⁻¹(y) is a single geometric point x, with local index deg B. Hence
the local index of P at x is at least 2·deg B≥4, impossible. Thus A'
is nonzero constant. Now N−1=deg P'=deg B'≤deg B−1, so
deg B≥N>D/2. This also contradicts deg A≥2.

For completeness, the geometric monodromy group of P(X)−T is primitive:
an imprimitive group would give a strict intermediate field between
k(P(x)) and k(x), k algebraically closed. By Lüroth it is k(h(x)).
Since P has only one pole, the intermediate place under infinity is
the sole place over the pole of T; choosing that place as infinity for
h makes h a polynomial, and then P is a polynomial in h. This produces
precisely the forbidden decomposition. At one of the index-two
critical points, inertia on the D sheets has one orbit of size two
and the other sheets are fixed, so the group contains a transposition.
A primitive group containing a transposition is S_D: the graph of all
its conjugate transpositions has invariant connected components, hence
is connected, and its edge transpositions generate S_D. In particular
the stabilizer of one generic root acts transitively on all other roots.
This proves that

    (P(X)−P(Y))/(X−Y)

is irreducible in k(X)[Y] and hence in k[X,Y] (it is monic in Y).
Its smooth projective normalization C is geometrically integral,
of genus g≤(D−2)(D−3)/2 by the plane curve genus bound for degree D−1.
The function T=P(X)=P(Y) on C has degree D(D−1). Over any finite
unramified T its geometric points are the ordered pairs of distinct
roots. In particular above T=0 there are exactly D(D−1) such points,
all unramified; the pair (0,0) is absent since P'(0)≠0.

## 3. Enforce all three traces on one curve over K

Choose c∈K with absolute trace 1 and impose on C

    U²+U=1/X+c,   V²+V=1/Y+c,   W²+W=1/T.

Use the smooth projective models, retaining these affine coordinates
off the poles. A K-point above a good value therefore has Tr(1/X)=
Tr(1/Y)=1 and Tr(1/T)=0. We verify the resulting curve is geometrically
connected and bound its genus, uniformly in c and the dimension.

On C, 1/X has exactly D−1 simple poles, at (0,β) with β≠0 a root of P.
The poles of 1/Y are the disjoint set (β,0). This follows either by
unramifiedness above T=0 or because P has a simple zero at zero;
there are no additional poles at T=∞. Consequently the first two
Artin–Schreier classes are independent over the algebraic closure:
a function with an uncanceled simple pole cannot be of the form R²+R.
Their degree-four cover C₄ has

    g₄=4g+4D−7 ≤ 2D²−6D+5.

Indeed each of the 2(D−1) branch points has two points above it, each
of different exponent 2 (a simple reduced pole). Riemann–Hurwitz gives
2g₄−2=4(2g−2)+8(D−1). The third class does not split there:
above a point (β,γ) with distinct nonzero roots of P the first two
covers are unramified and 1/T still has a simple pole. Such β,γ
exist since D≥5. Thus the final curve C₈ is geometrically integral.

Every pole of 1/T on C₄ lies above T=0; there are at most 4D(D−1).
The two previous ramification loci are disjoint, so its pole orders
are at most 2. At an order-two pole the leading double term can be
removed locally over the algebraic closure by subtracting R²+R for
a simple-pole R; any remaining pole is simple. Thus each possible
branch point contributes at most 2 to the different of C₈/C₄.
Riemann–Hurwitz yields

    g₈ ≤ 2g₄−1+4D(D−1) ≤ 8D²−16D+9 < 8D².

Discard points above T=0, infinity and any finite critical value.
There are ≤D+2 such geometric values and deg(C₈→P¹)=8D(D−1), so this
discards ≤8D(D−1)(D+2) points. Hasse–Weil leaves at least

    q+1−16D²√q−8D(D−1)(D+2)

rational points. If q≥1024D⁴, then 16D²√q≤q/2 and the displayed
quantity is positive (D≥5). At such a point X≠Y lie in H, T∈K* and
all three desired trace tests hold. Section 1 gives the six inputs.

## 4. Examples, scope, and sources

Independent checks in K=GF(2^14), L=GF(2^28) use the signed ratio pairs
(9,1), (11,1), (13,1), (17,1), (23,1), (11,3), (13,3), (19,7),
(17,9), (23,11). For example 13/3 modulo 16385 has integer slope 5466.
The program checks the polynomial identity in field coordinates, then
recomputes all sixty derivatives by full powers on the actual extension
inputs. These illustrative cases lie below the sufficient size bound;
they are neither needed to prove that bound nor a census. The program
constructs two conjugate trace-one roots when possible, a particularly
convenient way of obtaining examples; the proof above treats arbitrary
root pairs and applies for odd half-degrees too.

* Replay: odd-slope-twist-replay.py, Git blob 4d9428a83eedae81c83fcbecb65108fb812e1dfd.
* Its pinned elementary field-arithmetic companion: slope-nine-small.py,
  Git blob 20e99a94dbad64808dc076fbc1b8bb093b37e422.
* Complete JSON: 6c25757bc41201f9c0a911c3fab6b44c7ac59268,
  SHA256 18b18a7fd6accd55f8167db2c454de2a209f0c8344c077fa9de761426df3ca98.

For the standard monodromy/indecomposability correspondence see Hendrik
Lenstra and Michael Zieve, [A family of exceptional polynomials in characteristic three,
§2](https://dept.math.lsa.umich.edu/~zieve/papers/lz.pdf). For wild
Artin–Schreier ramification and Riemann–Hurwitz see Jeremy Booher and
Bryden Cais, [a-numbers of curves in Artin–Schreier covers](https://msp.org/ant/2020/14-3/ant-v14-n3-p02-s.pdf).
For the Weil bound see Kristin Lauter, [Geometric Methods for Improving
the Upper Bounds on the Number of Rational Points on Algebraic Curves over
Finite Fields](https://arxiv.org/pdf/math/0104247), §§1–2. These support
the background results; no assertion of priority for the new application
or completeness of its literature survey is made.
