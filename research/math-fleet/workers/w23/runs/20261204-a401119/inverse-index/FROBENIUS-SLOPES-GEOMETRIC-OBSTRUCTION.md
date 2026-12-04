# A uniform obstruction for Frobenius circle slopes via two poles and four trace characters

**Status and scope.** Ordinary geometric proof, not a Lean formalization or a
classification of all exponents. All local fields, embeddings, and character
arguments below are over an algebraically closed constant field unless stated
otherwise. The final paragraph separates the finite-field consequence from the
geometric proof. The counting argument uses an external effective Lang–Weil
theorem; the monodromy argument uses a finite permutation-group theorem.

**Theorem.** Let r=2^k, k≥1, K=F_q with q=2^m, L=F_(q²). Suppose m≥26k+72.
If d≡−1 mod(q−1) and d≡−r mod(q+1), then x↦x^d on L has a six-input
normalized derivative fiber, and the same holds for the equivalent slopes
−r and ±r⁻¹. In fact for *each* nonzero norm different from one there are
at least q/[16N(N−1)(N−2)] bad nonbase outputs of that norm, where
N=r²+6r+1. The integral counts exceed their real lower bound.
The cutoff is deliberately conservative. The proof applies to all
half-degree parities, including the previously blind case m/gcd(m,k) odd.

## 1. Finite-field rectangle and the two polynomials

The exact four-point quotient and all coordinate identities are proved in
fe81c7d12038e20763a28049076d07330dd1f368. Here is the specialization needed.
After inversion of the permutation and output q·r Frobenius, use the radial map
g(x)=x·Norm(x)^(-α), 2α≡1+r mod(q−1), g(0)=0.
The exponent of this map is 1−(q+1)α; modulo q−1 and q+1 it is respectively
−r and 1, agreeing with d⁻¹·qr. The exponent d is a unit by CRT. Tuplets
{x,x+1,x^q,x^q+1} with four distinct elements are in bijection with
(t,z) in K*² satisfying Tr(1/t)=0 and Tr(1/z)=1. Namely take A=Norm(x),
C=Norm(x+1), t=(A+C)/√(AC), z=(1+A+C)/√(AC). To invert, first recover
A+C=1/(1+z/t) and √(AC)=(A+C)/t. The quadratic for A,C splits because
Tr(1/t²)=0; the nonsplitting condition on the quadratic for x is
Tr(1/z)=1. Thus each cell yields one unordered increment-one input
pair for each member of the output's conjugate pair, provided the
output is nonbase. The complete inverse construction is given in the
companion note and checked on actual scalar powers.

Set L_k(a)=Σ_(i=0)^(k−1) a^(2^i), and define the polynomial
P(t)=t^(r/2)(1+L_k(1/t)); it is monic of degree r/2 with constant
term one. At v=t+z the output norm B and squared relative trace R are

    B=(t^r+z)v^r,        R=t z² P(t)² v^(r−1).                    (1)

The trace tag linking both variables is an actual rational function identity:
with a=1/t, h=1/z, L=L_k(a) and AS(y)=y²+y,

    B/R = AS((h+a)/(1+L)) + h+a.                                  (2)

Indeed L²+L=a^r+a, and after multiplying by (1+L)² the right side
is (h+a)(h+a+L²+L)=(h+a)(h+a^r), as is the left side from (1).
Consequently on R≠0, Tr(B/R)=Tr(1/t)+Tr(1/z). A nonbase output has
Tr(B/R)=1. To force a valid triple it suffices to force Tr(1/t_i)=0
on three different sheets plus this one shared trace-one tag.

## 2. A fixed-norm curve; pole orders and primitive monodromy

Fix any B∈K other than 0 or 1, and write F for an algebraic closure of K.
Choose γ,β∈F such that γ^r=B and β²=γ. In particular β≠0,1.
On v≠0 the first equation of (1) becomes t^r+t=v+B/v^r. Setting
y=t+γ/v gives

    y^r+y=v+γ/v,        t=y+γ/v,        z=t+v=y^r.                 (3)

Its smooth projective normalization C is integral. At either simple pole
of v+γ/v in F(v), for any extension valuation of a root y one has
r·ord(y)=−e, where e is the ramification index. Necessarily r|e, and
the polynomial has degree r. Hence it is irreducible and both v=0 and
v=∞ are totally ramified on C. It is separable since its derivative in y
is one. Elsewhere the affine model is smooth and étale over the v-line.

As a function on C, R from (1) is separable: dt=dv, dz=0, so
dR=z³P(t)² v^(r−2)dv is nonzero. Its only poles are:

| point above | ord(v) | ord(t) | ord(z) | pole order of R |
|---|---:|---:|---:|---:|
| v=∞ | −r | −1 | −r | (r+1)² |
| v=0 | r | −r | −r | 4r |

These follow directly from (3); for example at v=0 the pole γ/v
dominates y, whose pole order is one. Therefore C→P¹_R is a separable
cover of degree N=(r+1)²+4r. The two pole orders are coprime. The cover
is indecomposable: in any factorization C→D→P¹_R, if D has one point
above ∞ then the degree of D→P¹ divides both pole orders; if D has
two then each has a single point of C above it and the degree of C→D
divides both orders. All residue degrees are one, and there cannot be
more than two points. This includes arbitrary intermediate smooth curves,
not just rational functions. By the Galois correspondence the geometric
permutation group G on the N embeddings is primitive: a block corresponds
to a subgroup between a sheet stabilizer and G, hence to an intermediate
function field.

At R=∞ inertia has two orbits of the displayed sizes. Indeed its orbits
are local factors of the separable function-field extension and their
sizes are the local degrees (residue fields F). Its normal wild subgroup
W is a 2-group, and the inertia quotient by W has odd order. The
W-orbits on each inertia orbit all have one common size. On the odd
orbit this size is one. On the 4r-point orbit the number of W-orbits
is both a power of two and a divisor of the odd quotient order, hence
one. Thus W fixes the first orbit pointwise and is transitive on the
other. The latter is a *Jordan set*, of size 1<4r<N/2, since
N−8r=(r−1)²>0. By [Praeger and Shalev, *Bounds on finite quasiprimitive
permutation groups*, Theorem 3.1(ii)](https://doi.org/10.1017/S1446788700002895),
G contains A_N; we use only 3-transitivity. Their theorem applies to our
finite primitive group (every primitive group is quasiprimitive); here the
pointwise stabilizer of the complement contains W. This gives one
geometrically integral ordered-distinct-triple cover before attaching tags.
For the tame/wild inertia exact sequence see
[Stacks Project §15.114](https://stacks.math.columbia.edu/tag/09E3).

## 3. One local Galois element realizing two different sheet labels

Let E=F(R), and let Ê=F((R)) at R=0. Fix a separable closure of Ê and
take within it the algebraic separable closure of E. All geometric
embeddings of F(C) into this closure are raw sheets; a local automorphism
over Ê induces an automorphism of this global separable closure over E.

At t=0 equation (3), or equivalently the first equation of (1), gives
v^(r+1)=B. There are r+1 distinct nonzero values v. At each point t
is a local parameter since dt=dv and v is étale there. R/t has value
z²P(0)²v^(r−1)=v^(r+1)=B, so R is also a parameter. Each of these
raw sheets is embedded into Ê itself. On each sheet 1/t+B/R is regular:
the principal parts of the simple poles are identical. AS of any regular
power series has a solution in F[[R]], by Hensel lifting a root of
the residue polynomial (derivative 1). Thus the local AS characters
of 1/t and B/R agree on every one of these sheets.

There is also a point z=0, given by y=0,v=β,t=β. Write w=v+β.
The curve is étale over v here, so w is a local parameter. Equation (3) gives

    y^r+y=w²/(β+w),     y=w²/β+w³/β²+O(w⁴),
    1/y=β/w²+1/w+O(1).

The expansion also holds at r=2, since y^r then starts in degree four.
In its local field F((w)), AS-equivalence of 1/z=1/y^r to 1/y follows
by telescoping powers of Frobenius. Subtracting AS(√β/w) reduces its
polar part to (1+√β)/w, which is nonzero because B≠1. A Laurent
series with a nonzero simple pole is not AS of a Laurent series:
any pole of an AS element has even leading order. At this z=0 point
1/t is regular. Identity (2), an identity in the function field, now
shows the AS character of B/R is nontrivial in F((w)), whereas the
AS character of 1/t is trivial there. Here and below the
character of a rational function a means the action on roots of Y²+Y=a.

Embed this chosen separable local sheet field F((w)) into Ê^sep.
Because B/R is not AS in F((w)), the extension obtained by adjoining a
root of Y²+Y=B/R is separable quadratic. Its nonidentity automorphism
extends to an element θ of Gal(Ê^sep/F((w))). *The same* θ fixes all the
r+1 unramified sheets pointwise, since these take values in Ê; it fixes the
chosen z=0 sheet pointwise because its values are in F((w)). It flips the
base B/R root, it flips each of the r+1 attached simple-sheet 1/t roots
(their difference from the base root is in Ê), and it does not flip the
1/t root on the chosen z=0 sheet (both roots are in F((w))). No assumption
that the rest of the ramified sheets are fixed is made.

## 4. Independent characters on an arbitrary ordered triple

Fix any three distinct target raw sheets i,j,l, and let J be their
pointwise stabilizer in the absolute Galois group of E. Restrictions to
J of the four quadratic characters associated to

    1/t_i,   1/t_j,   1/t_l,   B/R

give a homomorphism J→F₂⁴. By 3-transitivity, some element of the global
Galois group takes *three* of the unramified simple sheets to this ordered
triple; conjugating θ (restricted to the global separable closure)
gives an element in J of image (1,1,1,1). Likewise two simple sheets
together with the chosen z=0 sheet can be carried to the same target
triple in any order. Conjugates produce (1,1,0,1), (1,0,1,1), and
(0,1,1,1). Conjugation permutes the sheet characters and fixes the
base character, since translating any chosen AS root by 1 does not
affect its flipping character. Subtracting from the all-ones vector gives
the three separate sheet coordinate vectors, and then the base vector.
Hence the image is all of F₂⁴. This proves degree 16 and connectedness
of the four-tag extension over the ordered raw triple's function field,
not just nontriviality of the four individual covers. The four vectors
need not come from a single element or from a single conjugation; they
come from elements of the *same stabilizer*, which is all that is needed.

For a nonempty open in the R-line avoiding branch points these are finite
étale covers; connectedness from transitivity gives geometrical integrality.
Equivalently this follows directly from the irreducibility of the successive
function-field cover over algebraically closed constants and the fact
that its generic point is reduced. For the AS exact sequence see
[Stacks Project §59.63](https://stacks.math.columbia.edu/tag/0A3J).

## 5. Rational points and an explicit uniform bound

Return to K. Choose any c∈K with Tr(c)=1 (absolute trace is surjective),
and twist the last tag equation to w²+w=B/R+c. Geometrically this only
translates w by a constant solving AS(e)=c, so the preceding connectedness
proof holds unchanged. On a good open the full ordered-triple-and-tags
curve is geometrically integral and defined over K; there is no
assumption about the constant field of an unspecified Galois closure.

Its affine closure in the three copies of (t_i,z_i,u_i), together with
R,w, is a component of ten equations: the six copies of (1), three
equations t_i(u_i²+u_i)=1 and the equation R(w²+w+c)=B. On the good
open these equations *are* the finite étale fiber cube with tags, and
removing the repeated-sheet diagonals is open-and-closed there. The
closure's degree is at most D=3⁴[4r(r+1)]³ by the affine Bézout
inequality (degrees 2r, 2r+2 for each pair and 3 for each tag).

Exclude H=R·∏_(i<j)(v_i+v_j)=0, where v_i=t_i+z_i. This is not
identically zero: v separates generic sheets, because primitivity gives
no proper subfield between F(R) and F(C), and v is not in F(R) (its
degree as a map from C is r<N). At most 4D geometric points of the
closure lie on H=0. At every remaining K-point R≠0 forces all t_i,z_i,
v_i,P(t_i) nonzero, and the tags plus (2) force precisely the two
required trace bits on each of three distinct cells. It is unnecessary to
remove branch fibers: these direct scalar equalities imply a physical
derivative collision without any smoothness condition.

[Cafure and Matera, *Improved explicit estimates on the number of solutions
of equations over a finite field*, Thm 7.1](https://arxiv.org/abs/math/0405302)
applied to the geometrically integral affine curve gives, when q>4D²,
at least q−D²√q−5D^(13/3) rational points before this deletion.
Since r≥2, D≤81(6r²)³<2¹⁵ r⁶. At m≥26k+72, the fractions of q
lost to D²√q and 5D^(13/3) are at most 2^(−6−k) and 5/128 respectively;
4D/q<1/16, and the size hypothesis q>4D² holds. Thus more than q/2
good rational points remain on this fixed-norm curve.

For each R, even on special fibers, there are at most N possible raw
C-points (the complete curve map has degree N), so there are at most
16N(N−1)(N−2) ordered distinct triples with all four AS-root choices.
The affine (t,z) model is smooth on v≠0; hence no extraneous affine
points must be added to this upper bound. There are therefore more than
q/[32N(N−1)(N−2)] distinct R values. At each, Tr(B/R)=1 makes the
quadratic X²+√R X+B irreducible over K, yielding **two** conjugate
nonbase outputs with three disjoint pairs each. The original power d
inherits this bound separately on each norm other than zero and one: if b is the radial
output then undoing the output Frobenius gives b₀ from b=b₀^(qr),
and inversion/normalization gives output b₀^(-d) at increment one for
the original permutation. This is a permutation of nonzero outputs, and
its norm action is a power automorphism of K* fixing 1. This proves the
stated bound for every norm other than zero and one.

**Limitations.** This is a rigorous ordinary argument invoking the cited
finite-monodromy and point-count results. It has no Lean checker receipt.
For general k the numerical half-degrees below the stated cutoff are not
settled here. For k=1 they are settled in 32f7179f02d3c27de91173c6ad20a6c9c9971c21;
for k=2 a separate uniformly replayed small-field table closes the finite
gap. Exponents whose normalized circle slope is not a Frobenius power
are outside this argument.
