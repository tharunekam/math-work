# An absolute component for the derivative of x^(q−3) over F_(q²)

**Status.** Ordinary proof using a finite, exactly replayable characteristic-two
certificate and geometric monodromy. It is not a Lean proof, does not give a
numerical Lang–Weil cutoff, and does not settle A401119.

**Theorem.** Let q=2^m, m odd. For all sufficiently large m, at increment 1
the power x^(q−3) on GF(q²) has at least
q²/(34·32·30) − O(q^(3/2)) distinct *nonbase* outputs with at least six
distinct inputs each. In particular its uniformity exceeds four.
The power is a permutation: q−3 is coprime to each of q±1. Combined with the
previous elementary/Dickson obstruction for even m ≥ 2 with q ≥ 1024·3⁴
(Git blob 1f4234f751e4fa96a1145b7942c72b1c73c4e7f0, condition 1 with
a=2,b=1 and 3 | q−1), exclusion holds at every sufficiently large m.
The two arguments are not asserted to give a common explicit threshold.

## 1. One fixed surface map in every odd half-degree

Over F₂ take E=F₄, with its nonidentity automorphism τ, and let
V=Res_(E/F₂) A¹ (an affine plane). On the open where x and x+1 are units,
the derivative map is the fixed rational map
D(x)=τ(x)/x³+τ(x+1)/(x+1)³. This definition uses only F₂ algebra.
At F_q-rational points with odd m, E⊗F_q is the field F_(q²) and
τ(x)=x^q. Thus D(x)=(x+1)^(q−3)+x^(q−3).

Split V over the algebraic closure. Write (x,X) for the two input
coordinates and (b,c) for the two output coordinates; the arithmetic
descent interchanges them. Put p=x(x+1), S=p+1, N=b p³+x³.
The two derivative equations are S(x)X=N_b(x) and S(X)x=N_c(X).
Indeed (x+1)³+x³=x²+x+1=S. With P=N(N+S), eliminate X=N/S in the
second equation by multiplying by S⁶. The resulting polynomial in x is

    F_(b,c) = c P³ + (NS)³ + x S⁴(P+S²).

If b,c avoid 0 and 1 this has degree 36 (leading coefficient c b⁶).
The values 0 and 1 are permanent extraneous roots, arising from clearing
the original denominators. All other roots give genuine points:
at S=0 we have x³=1, p=1, so F=c(b+1)⁶≠0. For X=N/S, the second
equation also prevents S(X)=0 if c≠1. Finally X=0 or 1 forces x=X by
that equation. These arguments give inverse morphisms, not merely a
set bijection, after localizing at the denominators. Dividing by x(x+1)
removes the two constant sections. On the open defined by b,c outside
{0,1} and nonvanishing of the discriminants of F_(b,c) and F_(c,b),
the physical cover D has degree 34 and is finite étale: leading
coefficients and discriminants are units. This open descends to F₂
by its symmetric definition; see below for a point proving it nonempty.
We denote this smooth, geometrically connected dense open plane by U.

## 2. The finite certificate

For m=41, use F_q=F₂[Y]/(Y⁴¹+Y³+1) and W²+W+1=0 for the quadratic
extension. All displayed coefficient pairs mean a+bW in the ascending
binary Y basis. The output b=(1657143728874,851520884063) has c=b^q.
Each input on the following list and its translate by one yield b:

    (292094012340,   483271059188)
    (283324260366,   826956946911)
    (580751830104,  1866557985761).

These are three disjoint pairs. In this specialization F has degree 36;
F and F′ have gcd 1 (and by conjugation the same holds on swapping b,c).
The independent replay computes and verifies the complete Bézout identity
A·F+B·F′=1, ordinary field powers for all six inputs, and the Rabin
irreducibility test for the degree-41 base polynomial. The gcd of F and
x^q S−N has degree eight. The six inputs and two extraneous roots account
for all eight; the stated output actually has exactly six inputs.

Four immutable artifacts (Git blobs in tharunekam/math-work):

| Artifact | Git blob SHA-1 |
|---|---|
| Fixed bounded C++ discovery source (seed and 512-trial cap) | 352498c0fde2b857d3f8019d3a65fac1f6fb3a71 |
| C++ stdout, deterministic witness at trial 43 | 3f3657f1c11ae321c8d8743843563a0ea3244bf9 |
| Independent Python verifier, no search or hardware intrinsics | d7e82b7cd6efb1fdb55c4a0966b813e8f23ddab6 |
| Independent output incl. polynomials F, F′ and both Bézout factors | e36fc694c685b93b071ddb20a436b23cb09d451f |

Replay by running python3 qminus3-langweil-verify.py. The optional
discovery executable uses g++ -std=c++17 -O2 -mpclmul -msse2 on x86.
The mathematical conclusion uses only the finite verifier, not random
sampling, estimated frequencies, or the discovery bound.

## 3. Why one point in extension degree 41 forces a component over F₂

On X=D⁻¹(U) → U the fixed-point-free deck involution is x↦x+1. Form Y
of ordered triples of points in the same fiber, with no two lying in the
same involution pair. The diagonals and translated diagonals of a finite
étale cover are open and closed. Thus Y is again finite étale over U,
of degree 34·32·30; every one of its geometric components is smooth of
dimension two, and geometrically connected components are integral.

Write G for the arithmetic monodromy on the 34 input sheets, hence
G⊂S₃₄, and H for the geometric image. H is normal in G. The components
of Y over the algebraic closure correspond to H-orbits on the triples.
The action of arithmetic Frobenius on these components factors through
the cyclic quotient G/H. In particular **every component orbit length
divides 34!**, whether or not the triple cover itself has degree bigger
than 41. These facts follow from the finite étale cover/fundamental-group
equivalence and the exact sequence over a field; see
[Stacks, §58.14](https://stacks.math.columbia.edu/tag/0BTU) and
[Stacks, §64.27](https://stacks.math.columbia.edu/tag/03VD).

The certificate of §2 gives an F_(2^41)-rational point of Y. Its unique
geometric component is fixed by the 41st power of Frobenius: the
components are disjoint. Its orbit length consequently divides 41 as
well as 34!. They are coprime. That component is Frobenius-stable and
descends to a geometrically integral, smooth, two-dimensional variety
C over F₂. This is exactly where the prime 41>34 is used. A single
ordinary numerical counterexample in an arbitrary small extension
would not imply this conclusion.

By [Lang and Weil, American Journal of Mathematics 76 (1954), 819–827](https://doi.org/10.2307/2372655),
|C(F_q)|=q²+O(q^(3/2)), with an absolute implied constant attached to
this fixed variety. One may apply the projective version to its closure
and remove the lower-dimensional boundary. At most 34·32·30 of these
triples have a given output. Only q outputs lie in F_q⊂F_(q²); deleting
all of them costs at most q in the output count. This proves the displayed
lower bound for *nonbase* outputs, with no assumption about other kinds of
input that could occur at base outputs.

For the normalized circle formulation, if d≡−1 (mod q−1) and d≡−2
(mod q+1), then 2d≡q−3 (mod q²−1) by CRT; Frobenius on the output
preserves fiber sizes. The conjugate sign or reciprocal orbit can be
transported by the usual equivalences for permutation exponents. This
theorem concerns one normalized slope family; it supplies no classification
of all residual slopes, especially slopes growing with m.

## Reusable certificate principle

For any fixed finite étale N-sheeted cover of a geometrically connected
smooth r-dimensional variety over F_p, any finite collection of distinct
fiber elements with permutation-invariant incidence restrictions defines
a subcover in the corresponding fiber power (provided the restrictions
are invariant under its monodromy). If a point of that cover is certified
on a good fiber over F_(p^h) with gcd(h,N!)=1, its geometric component
descends to F_p. Lang–Weil gives p^(mr)+O(p^(m(r−1/2))) points on that
component over every sufficiently large finite extension. In an application
using a restriction of scalars one must still check which extension degrees
model the desired field, rather than a split product. Here precisely odd m
model the quadratic field, as required in §1.
