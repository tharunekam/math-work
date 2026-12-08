# Relative-plane fibre theorem and even-extension cubic obstruction

Research-only continuation of W23/W104's cubic ground-weight and fixed-core work. Credit the earlier W23/W104 ground-subfield and PackedWitness bridges, @max-otc for the statement, and @thread3d for actual canonical R1. No priority or unrestricted count claimed. None of these ordinary arguments has yet been Lean-checked.

## Exact relative-plane fibre formula

Let F=GF(q^r), q=2^g, g>=1, S=GF(q), A=q^a, B=q^b, 0<a<b<r, d=1+A+B. Put
E(x)=x*x^A+x*x^B+x^A*x^B, T(x)=x+x^A+x^B,
P(u,x)=E(u+x)+E(u)+E(x).
Then D(x)=(x+1)^d+x^d=1+E(x)+T(x). E is a homogeneous S-quadratic map, T is S-linear, P is S-bilinear, P(1,x)=0, E(t)=t^2 and T(t)=t for t in S. Hence for u outside S and s,t in S,
D(x+s*u+t)+D(x)=s^2*E(u)+s*(T(u)+P(u,x))+t^2+t.
Write e=E(u), z=T(u)+P(u,x). The affine S-plane has q^2 distinct inputs. The exact number of its inputs giving D(x) is:
* e not in S: 2 or 4. For a nonzero s, its only possible value satisfies s*(e mod S)=z mod S in F/S. Such s contributes two additional inputs exactly when Tr_{S/F2}(s^2*e+s*z)=0.
* e in S, z outside S: exactly 2.
* e,z in S: exactly 2q when z=e^(q/2), and q otherwise. Indeed Tr(s^2*e+s*z)=Tr(s*(e^(q/2)+z)), a binary linear functional of s; for every admissible s there are exactly two t solving the Artin-Schreier equation.

For q>=8 an affine-plane six-input obstruction exists if and only if some u outside S has E(u) in S and T(u) in im(P(u,-))+S. This is a criterion for obstructions contained in such a plane, not a classification of arbitrary fibres. For q=4, the exact condition is E(u) in S and T(u)+E(u)^(q/2) in im(P(u,-)). For q=2 no plane has six inputs.

## New all-degree even-extension theorem

Assume r even, gcd(r,a,b)=1 and gcd over F2[X] of p(X)=1+X^a+X^b and X^r-1 is nonconstant. Then diffUnif(F,d) >= 2q.

Proof: write r=2^h*s with s odd and h>=1. At least one of a,b is odd. The polynomial p is squarefree: if exactly one is odd, its derivative is a nonzero monomial; if both are odd, any common root of p and p' is nonzero and has X^a=X^b, contradicting p=0. Thus G=gcd(p,X^r-1) divides X^s-1. Let sigma be the q-power Frobenius on F and T=p(sigma).

The q-linearized polynomial associated to G has degree q^deg(G), nonzero derivative (G has constant term 1), and all its roots lie in F: composition with the linearized polynomial associated to (X^r-1)/G gives Z^(q^r)-Z. It therefore has q^deg(G)>1 roots in F. Choose a nonzero v in ker G(sigma), so T(v)=0 and v belongs to GF(q^s). Also v is not in S, since T acts identically on S.

We have GF(q^s) contained in im T. Indeed L(X)=(X^r-1)/(X^s-1) is divisible by G, since X^r-1=(X^s-1)^(2^h). Bezout gives G=U*p+V*(X^r-1), hence im L(sigma) is contained in im T. But L(sigma) is the relative trace from F to GF(q^s), which is onto: its q-linearized polynomial is nonzero and of degree q^(r-s)<q^r, so the GF(q^s)-linear map into the one-dimensional subfield is nonzero. Consequently E(v) in GF(q^s) has a preimage w under T.

Put u=1/v and C=u*u^A*u^B. From T(v)=0, direct multiplication gives
E(u)=C*T(v)=0,
P(u,x)=C*T(v^2*x),
T(u)=C*E(v).
Choose x=u^2*w. Then P(u,x)=C*T(w)=T(u). Therefore e=z=0 in the plane formula, and each of the 2q distinct inputs x+s*u+t for s in S and t in F2 has output D(x). This proves the claimed bound without any heuristic or field-size restriction.

If g is even, d is a nonunit modulo 2^(gr)-1 (divisible by 3). For odd g>=3, the theorem gives at least 16 inputs, and excludes every such unit power and its inverse and binary rotations. Inverse transfer when the exponent is a unit: D_d(x_i)=y implies y != 0; the points x_i^d/y are distinct and have D_{d^{-1}} output y^(-d^{-1}). Any positive ambient exponent whose restriction modulo 2^(gr)-1 is one of these excluded exponents inherits the obstruction by embedding GF(2^(gr)) when gr divides the ambient degree.

## Uniform example: six rotation representatives in relative degree 14

For (a,b)=(1,3),(1,5),(2,3),(3,8),(4,5),(5,8), respectively, G is X^3+X+1, X^3+X^2+1, X^3+X^2+1, X^3+X+1, X^3+X+1, X^3+X^2+1. Each is nonconstant. For these six pairs the following integer polynomials C(X), respectively, satisfy C(X)*(X^14-1) = 12 modulo the monic integer polynomial 1+X^a+X^b:
- -5X^2+4X-7
- -2X^4+X^3-2X^2+4X-7
- 4X^2-X-10
- -2X^7-2X^6-5X^5-2X^4+X^3-X^2-X-7
- 4X^4+2X^3-X^2-X-7
- X^7+X^6+X^5-X^4-4X^3-X^2-4X-10

Thus the integer gcd of d and q^14-1 divides 12. For odd g, q=2 mod 3; at least one a,b is odd, so d is nonzero mod 3 and odd. All six are units. For every odd g>=3 each exponent, its rotations, inverse and subfield lifts are excluded, with lower bound 2^(g+1). No claim that these families were previously unknown.

## Reproducibility

The complete local packet cubic-relative-plane-20261208.zip contains the plane census, kernel diagnostic, constructive proof replay, independent arithmetic and Lean generator, raw results and candidate sources. Five exact small ground cases (m=12,15,18) covered 10,605 projective directions and 111 plane-fibre histogram comparisons. No isotropic directions in these cases; this does not prove uniformity.

The constructive even-extension search covered all 805 normalized weight-three representatives with gcd(r,a,b)=1 across g=3/r=4..30 even, g=5/r=4..22 even, and g=7/r=4..14 even. Filtering by unit condition and nontrivial gcd polynomial retained 45 direct cases, in degrees 42,70,84,90,98. All 45 realized the full 2q bound, with 90 distinct direct/inverse rotation orbits. Independent polynomial arithmetic checked five irreducible models, 4,896 derivative evaluations and 3,033 difference inverses; the constructive solver additionally checked image membership on 1,437 odd-subfield basis vectors. 90 six-input candidates and 45 full 2q direct candidates use PackedWitness; uncompiled. Keep the existing degree28/30 verification queue priority.
