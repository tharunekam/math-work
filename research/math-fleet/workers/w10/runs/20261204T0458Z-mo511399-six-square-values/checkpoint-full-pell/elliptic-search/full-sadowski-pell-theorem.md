# Rational formulas for the Sadowski five-input family

Let s²=33t²+46t+17, v=12t+7 and c=12t²+19t+8. Put F(x)=(1+x)(1+vx)(1+cx). Sadowski's five known square inputs on this Pell family are

- t and 4t+1,
- (21t+13+3s)/2 and (21t+13−3s)/2,
- (16t²+20t+5)(144t³+276t²+157t+24).

**Theorem (computer-assisted).** If x is a fixed rational function in Q(t,s) and infinitely many positive integral parameter pairs (t,s) give a positive integer x with F(x) an integer square, then x is identically one of those five functions. In particular every rational section with positive integral x at infinitely many such parameters belongs to the known list. The result concerning square *values* uses Siegel's theorem on integral points; classification of rational sections with a rational square-root function uses only the degree bound and finite linear algebra below.

This is a result about formulas holding along an infinite set of parameter pairs. It leaves open whether an individual triple has a sixth input, whether infinitely many triples have sixth inputs varying without a fixed formula, and the existence question for other coefficient triples.

## Denominators and finite branch points

Over K=Q(√33) introduce η=33t+23+s√33. Its conjugate is −32/η. Consequently K[t,s]=K[η,η⁻¹]. Write x=N(η)/D(η), coprime over K, and scale to algebraic integer coefficients. After multiplying a Bézout relation by one fixed algebraic integer one has UN+VD=C≠0 in O_K[η]. Integral t,s make η integral. At any parameter with integral x, D(η) divides C in O_K. Write D=ηʲD₀ with D₀(0)≠0. Along an infinite sequence, after taking a subsequence either |η| tends to infinity or its conjugate does. In the former case |D₀(η)| grows without bound for nonconstant D₀, while the conjugate tends to D₀ᵟ(0)≠0. Thus its absolute norm cannot divide the fixed nonzero norm of C. The other case follows by conjugation. D is therefore a monomial and x belongs to K[t,s]. Descent under the conjugation of K gives x in Q[t,s]; explicitly, average the coefficients of an expression in t,s with their conjugates.

Let X be the smooth projective Pell conic. The affine model has two geometric infinity points, conjugate over Q. If y²=F(x) has infinitely many of the indicated integral specializations, it has no finite branch point on X. To see this, consider its normalized double cover. If geometrically split there is no ramification. If geometrically connected, Siegel's integral point theorem requires genus zero and at most two geometric points removed from its smooth projective model, because the affine curve (t,s,y) has infinitely many integral points. Away from finitely many singular points these lift to rational points of the normalization; integrality of generators of the normalization, after excluding a fixed finite set of primes, gives the usual S-integral formulation. All places above the two infinities of X are removed. Conjugation gives the same ramification type at both. If both split there are four removed places. If both ramify, Riemann–Hurwitz for a connected double cover of a genus-zero curve already accounts for all ramification allowed in genus zero. In either case a finite branch point rules out an infinite integral set.

For a positive constant x, v=−1/x is a simple zero of F(x) away from the two roots of c−v (which are 3 and 4). It is unramified in the conic's double cover of the v-line, whose quadratic discriminant has no rational zero. Thus positive constant inputs cannot supply an infinite set. The constant sections x=0 and −1 have no positive values.

## The pole-order bound

For a nonconstant regular x the orders of its poles at the two infinities agree, say d≥1. Let T be all points of X over infinity, 0,1,−5,4,3 and the two roots of c in the v-line. There are at most 16. Outside T the three functions x+1, x+1/v, x+1/c are integral, and their pairwise differences are units. If there are no finite branch points, their product F(x)/(vc) has even valuation there. The compositum adjoining their square roots s₁,s₂,s₃ over the algebraic closure of the constant field is unramified outside T.

Write Dₖ for its degree. For all four sign choices apply the height bound for w=(s₁−ε₂s₂)/(s₁−ε₃s₃) derived in polynomial-section-theorem.md. Both w and 1−w are units away from places above T. Each height is at most Dₖ(|T|−2)≤14Dₖ by Riemann–Hurwitz. At each place over either infinity, one sign choice gives a pole of order ed, e its ramification index over X. Summing gives 2dDₖ≤56Dₖ, hence d≤28. Even d is included: although its odd pole order for F(x) prevents a rational square on X, a double cover ramified precisely at the two infinities could in principle have infinitely many integral specializations.

## The two-place Padé calculation

Use r=(21t+13+3s)/2. The same conic is r²+A(v)r+B(v)=0 as in conic-affine-theorem.md with k=1/2. Parametrize it by z₀=(r+1)/(v−1) and change chart to z₀=7+1/z. Then v=V/D and c=W/D², where

D=37z²+49z/4+1,

V=67z²+67z/4+1,

W=2776z⁴+6775z³/4+6199z²/16+315z/8+3/2.

The roots of D are the two infinities and have field of definition K. At z=∞ none of the five collision values of v occur. Express x=X/Dᵈ with deg X≤2d and gcd(X,D)=1. The numerators of its three original factors are N₁=Dᵈ+X, N₂=Dᵈ⁺¹+VX, N₃=Dᵈ⁺²+WX. If there is no finite branch point, their odd zeros occur in pairs and can occur only above v=1 (first and second factors), v=0,−5 (first and third), or v=4,3 (second and third). None occur at a root of D. Vanishing at z=∞ outside these fibers has even order.

Factor the five collision quadratics V−v₀D over Q. The fibers at 1,−5,4 split; those at 0,3 stay irreducible. Selecting odd zeros of the three pairs in Galois-invariant sets gives 64 possibilities with even degrees for the resulting monic squarefree factors A,B,C respectively. The numerators are λAf², λsBg², λt₀Ch² for rational nonzero constants and rational polynomials f,g,h with degree bounds

l=d−deg A/2, j=d+1−deg B/2, h₀=d+2−deg C/2.

Use the residue field Q[z]/D=K. The classes of s and t₀ in Q× modulo squares must make V A/(sB) and W A/(t₀C) squares in K. Whenever a choice exists for one ratio, there are exactly two candidate rational squareclasses, differing by 33: the kernel of Q×/Q×²→K×/K×² is {1,33}. At any of the good inert primes used below the leading ratio is a unit, so the scalar has even valuation there and may be normalized to a unit using a rational square. Its two rational classes reduce to distinct squareclasses in the residue field Fₚ. Trying both classes for each scalar covers all rational candidates.

Write M for the monic normalization of D. In the residue rings modulo powers of M, take square roots S₁²=VA/(sB), S₂²=WA/(t₀C) by Hensel lifting. If a root is absent mod M, that scalar assignment is impossible. Either sign of a lift gives the same linear conditions after changing the sign of the corresponding g or h. The numerator identities give

sB(S₁f−g)(S₁f+g)=Dᵈ(V−D)/λ,

t₀C(S₂f−h)(S₂f+h)=Dᵈ(W−D²)/λ.

Thus g≡S₁f and h≡S₂f modulo Mᵈ. In addition,

sBS₁(S₁f−g)/(V−D) − t₀CS₂(S₂f−h)/(W−D²) ≡ 0 modulo M²ᵈ.

This follows by multiplying by the local unit 2f and subtracting the two preceding identities after division by their respective unit factors. The remaining terms contain squared remainders, each divisible by M²ᵈ. For d≥3 the bounds on g,h are less than 2d, so their residues modulo Mᵈ determine them as ordinary polynomials. Enforcing the degree bounds on these remainders and the additional congruence gives homogeneous linear equations on the l+1 coefficients of f.

For d≥3 there are 256 labeled scalar choices per degree. At each of the inert primes 43 and 47, across all 3,328 odd cases d=3,5,…,27 the same single nullspace survives. It has dimension one for d=5, with label sets given by both points over −5, both points over 4 together with the degree-two point over 3, and their union. It gives the known quintic. Its two scalar ratios are nonsquares mod 43, which determines both rational squareclasses since the rational kernel classes reduce distinctly. The same conclusion holds independently mod 47. A full-column minor nonzero modulo a good prime excludes a rational solution, and rank one below full bounds the rational nullity by one. The known quintic supplies that rational line. Having fixed the line of f, the two remainder identities determine g and h up to the absorbed signs, and the nonzero right-hand side fixes λ up to the scale of f, thus x uniquely. For even d=4,…,28 all 3,328 matrices have full column rank modulo 43. Modulo 47, 2,496 assignments fail the residue-square test and the other 832 have full column rank. Either prime excludes every case.

For d=2 the bound on h can equal four. Allow an extra unknown constant times M² in h in that case; the degree-two script carries it into the additional linear congruence. At each of the primes 47 and 53, 184 of the 240 feasible cases fail the residue-square test and the other 56 matrices have full column rank. For d=1 all regular functions are affine in (v,r). The nonvertical cases were checked in conic-affine-theorem.md using necessary odd-zero conditions up to a constant squareclass, leaving only r and its conjugate. In the vertical case, scalar times square over the double cover means the base product is either scalar times a square or scalar times Δ times a square in Q(v). The degree-one coefficient comparisons in this packet and the affine packet have no isolated k=1/2 candidates beyond t and 4t+1. These checks use the zero patterns, so allowing an arbitrary constant scalar introduces no additional function.

This accounts for all possible pole orders under the necessary no-finite-branch condition. All five listed functions have the previously known square identities. The result neither supplies a new integer sextuple nor excludes one at a single t.
