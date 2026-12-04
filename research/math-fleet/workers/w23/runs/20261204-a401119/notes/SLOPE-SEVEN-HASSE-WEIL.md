# A slope-seven obstruction in every even half-degree

**Ordinary mathematical proof, not a Lean checker receipt.** Let m be a positive
even integer, q=2^m, K=GF(q), L=GF(q^2), and d=3(q−1)−1=3q−4. We show that
some normalized derivative value of x↦x^d on L is attained by at least six
distinct inputs. Thus this power is not differentially 4-uniform. The
exponent is a permutation exponent: d≡−1 mod (q−1), d≡−7 mod (q+1), and the
powers of 2 mod 7 are 1, 2, 4, never −1. This excludes one infinite slope
family, not all admissible exponents in OEIS A401119.

## Circle pairs and a base pair

Write T_m for the absolute trace from K to GF(2). For every h in
H={h∈K^×: T_m(1/h)=1}, the equation w²+hw+1=0 is irreducible over K
(the scaled Artin–Schreier equation has right side h⁻²).
Its two roots in L are w,w⁻¹ with w^q=w⁻¹. The element x=(1+w²)⁻¹ satisfies
x^q=x+1, x=w⁻¹/h, x+1=w/h. The two choices of w yield the one unordered
pair {x,x+1}; different h give distinct pairs, since w²=(x+1)/x determines w uniquely, and swapping x with x+1
replaces w by its inverse while preserving h=w+w⁻¹.

Let D_i(h)=w^i+w^(−i), so D_0=0, D_1=h, D_{i+1}=hD_i+D_{i−1}. The two
congruences on d give (x+1)^d+x^d=hD_7(h). Now
(hD_7(h))=(D_4(h)+D_3(h))², so write P(h)=D_4(h)+D_3(h)=h⁴+h³+h.
Independently, a nonzero base-field output b has an ordinary base pair
if T_m(1/b)=0: solve z²+z=1/b in K; z(z+1)≠0 and z⁻¹+(z+1)⁻¹=b.
The base pair is disjoint from the circle pairs, since x^q≠x on the latter.
Consequently, two distinct h∈H with the same nonzero b=P(h)² and
T_m(1/b)=0, or three distinct h∈H producing the same b, witness the claim.

## Conjugate collision and rational trace conditions

First let m=2e be a power of two, with e≥8. Put r=2^e and F=GF(r)⊂K.
Every element of F has absolute trace zero in K. We seek an h∈H with
P(h)∈F. Such h is outside F; its distinct conjugate h^r has the same
output and lies in H. If P(h)≠0 the ordinary base pair is automatic.

For c∈F^×, write k(c)=c³+c²+1. The cubic k is irreducible over GF(2)
(it has no binary root) and has no root in K since 3 does not divide 2e.
If h²+ch=k(c), expanding gives P(h+c)+P(h)=0. The quadratic over F is
irreducible precisely when T_e(k/c²)=1, and the two roots are then h,h+c
with h^r=h+c. Since e is even, T_e(k/c²)=T_e(c+c⁻¹). Also
T_m(1/h)=T_e(1/h+1/(h+c))=T_e(c/k). Finally, P(h)=h·k(h) cannot vanish.
It suffices to find c∈F^× with

    T_e(f(c))=T_e(g(c))=1,   f(c)=c+c⁻¹,   g(c)=c/k(c).

## Count via three Artin–Schreier curves

Let S_v=Σ_{c∈F^×}(−1)^{T_e(v(c))}. The exact number of suitable c is
N=(r−1−S_f−S_g+S_{f+g})/4.

For v=f,g,f+g, the curves Y²+Y=v(X) are geometrically integral (each has
an odd-order pole) and we use their smooth projective models. All poles
are simple: those of f are 0 and ∞; those of g are the three distinct
nonrational roots of k (k′=X² is coprime to k); the two sets are disjoint.
The genus for t simple geometric poles in characteristic two is t−1,
giving genera 1, 2, and 4. See Rachel Pries and Hui June Zhu,
[The p-rank stratification of Artin-Schreier curves, §2.2, Lemma 2.6](https://arxiv.org/pdf/math/0609657).

Over a rational nonpole x the number of points upstairs is
1+(−1)^{T_e(v(x))}. A rational simple pole has a single rational ramified
point above it. For f and f+g the two omitted arguments 0 and ∞ are
rational poles, so #C_v(F)=r+1+S_v. For g both are nonpoles with value 0,
giving #C_g(F)=r+3+S_g. Thus the Hasse–Weil bound yields

    |S_f| ≤ 2√r,      |S_g+2| ≤ 4√r,      |S_{f+g}| ≤ 8√r.

For a reference see Kristin Lauter (appendix by Jean-Pierre Serre),
[Geometric methods for improving the upper bounds on the number of rational
points on algebraic curves over finite fields, §1, inequality (W)](https://arxiv.org/pdf/math/0104247).
The opposite inequality follows here also by taking the additive quadratic
twist Y²+Y=v(X)+a for T_e(a)=1: unramified fibers add to two and ramified
fibers contribute one point to each model, giving total 2(r+1).

It follows that N≥(r+1−14√r)/4>0 for r≥256. This proves the six-point
obstruction in every dyadic half-degree m≥16. The same argument works if
e≥8 is even and 3∤e, without requiring e to be dyadic.

## Three small degrees and transfer

For the remaining dyadic m=2,4,8 the companion replay verifies six actual
full-field inputs using binary polynomial arithmetic, not just the trace
test. Each K is encoded in a binary polynomial basis; L=K[U]/(U²+U+η)
is packed a+bU↦a+2^m b, with η of absolute trace one.

| m | K modulus, η | d | b | six actual x with (x+1)^d+x^d=b |
|---:|:------------|---:|---:|:---------------------------------|
| 2 | 7, 2 | 8 | 1 | 2,3,4,5,6,7 |
| 4 | 19, 8 | 44 | 13 | 8,9,20,21,30,31 |
| 8 | 285, 32 | 764 | 112 | 340,341,402,403,442,443 |

The underlying h lists are [2,3], [2,10], and [40,87,233]; the last
case uses three circle pairs and has T_8(1/112)=1, so a base pair would
not work. Reproduce with Python 3: python3 slope-seven-small.py. Immutable
Git blobs in tharunekam/math-work:

- slope-seven-small.py: 803f69aebf933a32f910bbdeda2ee3f33907d9fa
- slope-seven-small.json: e4135295c2749cd0ba20ba9be80aca5f22e9fbe7

Finally let m=m₀j, where m₀=2^{v₂(m)} and j is odd. The degree-2m₀ field
embeds in the degree-2m field. Modulo 2^{2m₀}−1 we have
2^m=(2^{m₀})^j≡2^{m₀}, hence 3·2^m−4 and 3·2^{m₀}−4 induce identical
positive powers on the smaller field, including at zero. Embed all six
distinct inputs and the output from the dyadic case. This proves the
stated exclusion for every even positive m.

This is a worker research note with ordinary proofs using established
finite-field and curve theorems. It is not an upstream submission or a new
universal classification. No priority claim is made.
