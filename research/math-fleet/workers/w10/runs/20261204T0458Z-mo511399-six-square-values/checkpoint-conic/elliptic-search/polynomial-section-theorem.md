# Polynomial square inputs on a two-parameter split-cubic family

Fix a rational k with 0<|k|<1. Let h=(1+k)/(1−k), b=1+h(u+1), t=k²u−(1−k)² and c=1+b(t+1). These coefficients arise in an attempted construction for MathOverflow question 511399. The function

F(x)=(1+x)(1+bx)(1+cx)

is a cubic in x over Q(u).

**Theorem (computer-assisted).** All x in Q[u] with F(x) a square in Q[u] are the following.

| Parameter | Polynomial inputs |
|---|---|
| Every k | −1, 0, u, t |
| k=−3/5 | Additionally (u−11)/16 |
| k=4/5 | Additionally (9u+6)/4 |
| k=1/2 | Additionally (b²+b−11)(b³+2b²−18b−27)/108 |

In particular the existing Sadowski example is the only non-affine polynomial square input. The result permits extra square inputs at individual integer specializations. The source question asks for six such inputs on a single triple and remains unresolved here.

**Coordinate.** Use v=b as the independent variable, so Q[v]=Q[u]. Put Z=−(k+2)/k, P=1/k², Q=(1+k)/(1−k), m=k²(1−k)/(1+k). Then c=1+m v(v−Z) and c−v=m(v−P)(v−Q). The five values 1,0,Z,P,Q are pairwise distinct. The only potential equality P=Q requires k³+k²+k−1=0, which has no rational root. Other equalities are excluded immediately in the stated domain.

## Uniform degree bound

For constant x other than −1 and 0, F(x) has odd degree three and cannot be a square. For positive-degree x let d=deg x. The degree 3d+3 of F(x) is even only for d odd.

Extend constants to the algebraic closure of Q and write K for the compositum of the three quadratic extensions obtained by adjoining s₁=√(x+1), s₂=√(x+1/v), s₃=√(x+1/c). Let D be its degree over the rational function field and X its nonsingular projective curve. Let T be infinity, 0,1,Z,P,Q and all roots of c. There are at most eight places in T. Write S for the places of X above T.

Outside T all three radicands are integral, their pair differences are units, and their product is F(x)/(vc), of even valuation. Consequently at most one has positive valuation and that valuation is even. The extensions defining K are therefore unramified outside T. Both signs of each sᵢ±sⱼ are S-units because they are integral away from T and their product up to sign is a pair difference, invertible away from T. Riemann–Hurwitz applied to X→P¹ gives 2g(X)−2+|S|=D(|T|−2), as the ramification contribution over each place of T is D minus the number of its inverse images.

For each ε₂,ε₃ in {−1,1} set w=(s₁−ε₂s₂)/(s₁−ε₃s₃). Both w and 1−w are S-units. When w is nonconstant its inverse images of 0,1,∞ lie in S. Applying Riemann–Hurwitz to the map w gives H(w)≤2g(X)−2+|S|≤6D, where H(w) is its total pole order. The same upper bound holds when w is constant.

At each place of ramification index e above infinity the three sᵢ have order −de/2. The ratios s₂/s₁ and s₃/s₁ have residue ±1. Exactly one choice of the two signs makes the numerator grow with order −de/2 and the denominator have order de/2. For the latter claim, multiply by the opposite signed sum; the product is 1−1/c, a unit at infinity. This pole contributes de to the sum of all four H(w). Summing over infinity gives dD≤24D, hence d≤24.

## Eight possible allocations of odd zeros

Use monic polynomials A,B,C whose roots are the zeros of odd multiplicity of 1+x, 1+vx, 1+cx respectively. Each odd zero must occur in exactly two factors. A common zero of the first pair is only possible at 1; of the first and third, only at 0 or Z; and of the last pair, only at P or Q. The first two factors have degrees d and d+1, so their odd-root sets have odd and even cardinalities. The possible root sets are exactly the eight rows below. The empty set represents the polynomial 1.

| A | B | C |
|---|---|---|
| 0 | ∅ | 0 |
| 0 | P,Q | 0,P,Q |
| Z | ∅ | Z |
| Z | P,Q | Z,P,Q |
| 1 | 1,P | P |
| 1 | 1,Q | Q |
| 1,0,Z | 1,P | 0,Z,P |
| 1,0,Z | 1,Q | 0,Z,Q |

Let r be the leading coefficient of x. There are uniquely monic polynomials f,g,h with 1+x=rAf², 1+vx=rBg², 1+cx=rmCh². Their degrees are l=(d−deg A)/2, j=(d+1−deg B)/2 and L=(d+2−deg C)/2. Thus

vAf²−Bg²=(v−1)/r and cAf²−mCh²=(c−1)/r.

## Finite calculation for odd d from 3 to 23

For a monic polynomial use a hat to indicate reversal at infinity, normalized to constant coefficient one. Let y=1/v, F=f̂, G=ĝ, H=ĥ, and ĉ=y²c(1/y)/m. Define the formal series S₁=√(Â/B̂), S₂=√(ĉÂ/Ĉ), both with constant coefficient one. The last two identities imply

B̂(S₁F−G)(S₁F+G)=yᵈ(1−y)/r,

Ĉ(S₂F−H)(S₂F+H)=yᵈ(1−Zy)/r.

Both R₁=S₁F−G and R₂=S₂F−H have order at least d. Therefore the coefficients of S₁F from j+1 to d−1 vanish, as do those of S₂F from L+1 to d−1. Also,

B̂S₁ R₁/(1−y)−ĈS₂ R₂/(1−Zy)=O(y²ᵈ).

Indeed after multiplying the left side by 2F, the two identities cancel their common term yᵈ/r, leaving B̂R₁²/(1−y)−ĈR₂²/(1−Zy). Since F(0)=1 the displayed bound follows. G and H are the Taylor truncations of S₁F and S₂F at j and L. These necessary conditions are homogeneous linear equations in the l+1 coefficients of F, whose constant coefficient must be one.

The exact computation in pade_sections.py substitutes y=4k²(1−k)s. The series coefficients then lie in Z[k]; the scaled root values and the normalized quadratic ĉ are given explicitly in the program. For each d and each of the eight allocations, a modular evaluation selects l+1 independent rows. The program computes the determinant of that minor over Z[k] using exact polynomial divisions. Every possible k must be a rational root of this exact nonzero determinant. Modular evaluation alone supplies no exclusion. All 88 chosen minors, including their row indices, degrees, and rational roots in the admissible interval, are recorded in pade-degree-*.json. Their largest degree is 468.

Exactly one of the 88 determinants has an admissible rational root. It is k=1/2 for d=5, A=v−Z and B=(v−P)(v−Q). Substitution into the full rational linear system gives a unique F with F(0)=1. The coefficient at yᵈ in S₁F is 1/(2r), fixing the leading coefficient. Reversing F gives precisely the quintic in the theorem. Direct factorization gives F(x) equal to the square of

(v−4)(v−3)(v+5)(v²−v−9)(v²+5v+3)(v²+5v+9)/3888.

The degree-one proof and exact exceptional factor checks appear in affine-section-classification.md. Its independent finite computation also shows that the two exceptional affine points cannot accompany the full original four-point split at positive integral u. Together with the degree bound this completes the proof.

**Integral specialization consequence.** For fixed k, if a given rational section x(u) in Q(u) takes integral values at infinitely many integers u, it must be a polynomial. Write x=N/Q with coprime integer polynomials over Q[u]. There are integer polynomials U,V and a nonzero integer D with UN+VQ=D. Whenever Q(n)≠0 and x(n) is integral, Q(n) divides D. A nonconstant Q is therefore impossible on an infinite set. The conclusion concerns individual fixed sections over Q(u). Sections over the quadratic extension obtained by splitting the companion roots and isolated specializations can supply extra witnesses.
