# Slope two is excluded in every dimension of the A401119 conjecture

**Theorem (ordinary, not Lean).** For every m≥6 the power x↦x^(2^m−3)
on GF(2^(2m)) is a permutation with differential uniformity at least six.
Equivalently, a power normalized to d≡−1 mod (q−1) and d≡−2 mod (q+1)
can never contribute to a(2m) in the range of the conjecture: the Frobenius
rotation 2d≡q−3 mod (q²−1) has exactly the same derivative sizes. This
conclusion also transfers to its inverse permutation and Frobenius rotations.
No claim classifies all powers, and the finite and geometric proofs below
have not been translated to the Lean kernel.

The preceding manuscript 6a9c0575ebd51412c4e8d7b613ce46bc5a532050 gives
a permanently defined, 34-sheeted derivative cover and a triple component
over F₂, rigorously certified at the prime half-degree 41. This supplement
makes its point-existence bound explicit, checks *every* remaining odd
half-degree, and gives a short even-half-degree proof. Here q=2^m.

## An absolute explicit cutoff: odd m≥100

Use affine coordinates (x_i,X_i) for the three inputs and (b,c) for the
output in the split model. The six equations S(x_i)X_i=N_b(x_i) and
S(X_i)x_i=N_c(X_i) have total degree at most seven in these eight
coordinates. Changes from the split coordinates to an F₂-basis are
invertible linear, so degree bounds survive descent. The affine closure
C of the absolute component is a component of this zero set: on the good
open the actual relations identify the scheme with the smooth finite étale
fiber cube, and the three distinct-pair condition is open and closed
there. Thus deg C≤7⁶ by the affine Bézout inequality.

Let N(z)=z·τ(z) in split coordinates. Set

    H=(b+c) · ∏ᵢ N(xᵢ)N(xᵢ+1) · ∏ᵢ<ⱼ N(xᵢ+xⱼ)N(xᵢ+xⱼ+1).

It is defined over F₂, degree ≤25 and not identically zero on C: the
degree-41 certified point has b≠c and three disjoint pairs of nontrivial
inputs. The closed affine surface C' specified by adjoining tH=1 on C
is geometrically integral, F₂-defined, and has degree ≤26·7⁶<2²².
For every odd m, **every** rational point of C' gives three disjoint,
valid pairs at a nonbase output, even if the output lies off the good
étale open: the homogeneous cleared equations hold, and direct division
by x_i³(x_i+1)³ is legitimate everywhere on H≠0. The factor b+c excludes
the base-field output.

Apply [Cafure–Matera, *Improved explicit estimates on the number of solutions
of equations over a finite field*, Thm 7.1](https://arxiv.org/abs/math/0405302).
For an absolutely irreducible affine surface of degree D and q>6D²,

    |#C'(F_q)−q²| ≤ (D−1)(D−2)q^(3/2)+5D^(13/3)q.

For q≥2¹⁰⁰, D<2²² gives D²/√q<2^(−6); also
5D^(13/3)/q<5·2^(−14/3)<1/4. The hypothesis q>6D² holds. In
particular #C'(F_q)>q²/2. This proves existence for every odd m≥100,
without computing coordinates for the component. The earlier asymptotic
lower bound on the number of distinct nonbase outputs still holds.

## Complete finite coverage for odd 7≤m<100

For r|m with m/r odd, GF(2^(2r)) embeds into GF(2^(2m)); on that
subfield the r-th and m-th binary Frobenius iterates agree, since
m≡r mod 2r. The q−3 power on nonzero inputs and hence its three derivative
pairs restrict verbatim to the corresponding power in dimension 2r.
The 25 minimal divisors ≥7 for the 47 odd m in this interval are

    7, 9, 11, 13, 15, 17, 19, 23, 25, 29, 31, 37, 41,
    43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97.

The table explicitly gives one fiber in each minimal field: 158 distinct
ordered inputs in total across the 25 independent fields, at least six
per field. An independent arbitrary-precision Python implementation
checks Rabin irreducibility of every base polynomial and that the tower
constant has absolute trace one, then computes both full field powers
for each input and checks the complete divisibility cover. The archived
degree-41 witness is reused rather than rediscovered.

| Artifact | Git blob in tharunekam/math-work |
|---|---|
| Bounded C++ generator; input m and decimal low bits of its irreducible modulus; at most 256 deterministic samples | 6b56386c46945e616143ea2429ffe70f0f33868e |
| Exact witness rows: m, decimal low modulus, hexadecimal tower constant, trial number, output and all inputs | ed096f6dbb6c98cd9f4ad3ce449fbc004268c171 |
| Independent verifier, no machine intrinsics or search | 115bb515eae9b9df8a943d09115db4c957bfc7e7 |
| Independent replay, all 25 fibers, all 47 degrees, 4 even controls | 2f32bfc2b06cea7702d154c175e3f6808d243712 |

Compile the optional generator using g++ -std=c++17 -O2 -mpclmul -msse2.
The proof uses only the supplied witnesses and checker: run
python3 qminus3-effective-verify.py qminus3-effective-witnesses.tsv.
Numeric equality is independently available without trusting the
discovery code. The effective estimate is applied only above this range.

## Even m: a trace-form proof, including a density lower bound

This is the s=2 specialization of the fleet's quadratic trace obstruction
for Frobenius slopes; the four-point partition also gives a count.
Suppose m≥8 is even. Let ζ∈F₄ be a primitive cube root. The set

    A={t∈F_q : Tr(t)=Tr(t/ζ)=1}

is an affine space of binary dimension m−2: these are two independent
linear forms by trace-pairing nondegeneracy and ζ⁻¹∉F₂. The quadratic
form Q(t)=Tr(t³) has binary polar form B(u,v)=Tr((u²+u^(q/2))v).
By trace nondegeneracy its radical is exactly F₄, because squaring
u²=u^(q/2) gives u⁴=u, and squaring is injective. A subspace on which
B vanishes has dimension at most 2+(m−2)/2=(m+2)/2, by passing to the
nondegenerate symplectic quotient. Since m−2>(m+2)/2, the direction
space of A has vectors u,v with B(u,v)=1. Partition A into translates
of their four-element span. The four values of Q on each translate
sum to one; in particular at least one is zero. Thus at least q/16
elements t of A have Q(t)=0. All are nonzero.

Put h=1/t. Because Tr(1/h)=1, the two roots of w²+hw+1=0 are conjugate,
nonbase elements of the norm-one circle: dividing by h² gives the
Artin–Schreier criterion Tr(1/h²)=1. They are distinct, mutually inverse.
For either root w, x=1/(1+w²) satisfies x^q=x+1; also x=w⁻¹/h and
x+1=w/h. For the normalized exponent d, this derivative is

    x^d+(x+1)^d = h·(w²+w⁻²)=h³.

Replacing h by ζh gives a second distinct conjugate pair: its reciprocal
has trace one by the definition of A, and its derivative is still h³.
The h values distinguish the pairs, since the possible recovered circle
elements are exactly w and w⁻¹. Finally Tr(1/h³)=Tr(t³)=0 yields a base
pair at that output: choose z²+z=t³, then z(z+1)=t³≠0 and
z⁻¹+(z+1)⁻¹=h³. The three pairs are disjoint. Distinct t need not produce
distinct outputs, but the map t↦t⁻³ has fibers of size at most three.
Consequently at least q/48 distinct outputs have six inputs. Squaring the
output transports this statement from d to q−3.

At the remaining m=6, the restriction to GF(16) has q−3=61≡1 mod 15,
so its increment-one derivative has all 16 points in a single fiber.
This completes every m≥6. For independent checks the verifier also
replays individual m=2,4,8,16 witnesses. The latter two use existing
fleet data, respectively blobs b382d718eed5fb5a99fd40592d423934a7b05056
and 13227f8970cf61869ccec7fc5153537058ebd26b: the degree-32 witness
for normalized d is reused by squaring its output. These controls are
not required for the even-m proof.
