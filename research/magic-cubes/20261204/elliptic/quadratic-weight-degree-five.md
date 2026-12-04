# A column of degree five cannot close at quadratic weight

Let v be a degree-two rational weight on a rational parameter line over Q. For a candidate column let b/v=u³ and (1−b)/(1−v)=w³ be rational cubes. Another column b' with corresponding u',w' is compatible if (b'−v)/(b−v) is a nonzero rational cube. Require v,b,b' distinct and generically outside 0,1,infinity.

**Theorem.** Every b occurring in a compatible pair has degree of the form 2+3k with k≥2. In particular no pairs whose lower column degree is two or five can occur. The second column is of arbitrary degree in this statement. The result concerns an identity over Q(s) for a quadratic v, rather than an isolated numerical specialization.

Let v=A/C and 1−v=B/C in coprime binary quadratics, A+B=C. We claim u,w have the same pole divisor H and that deg(b)=2+3deg(H). At a point where v is finite and different from 0 and 1, the common identity b=vu³ and 1−b=(1−v)w³ makes all poles coincide with equal orders. At a zero of v of order e∈{1,2}, b can have neither a pole nor a nonzero finite value: a pole would have order simultaneously congruent to −e and zero modulo 3, while a nonzero finite value would contradict e nonzero modulo 3. Thus b has a zero of order e+3h with h≥0; u,w have no poles there. The argument at v=1 is the same after replacing b,v by 1−b,1−v. At a pole of v of order e∈{1,2}, b must have a pole: otherwise at least one of b and 1−b is a unit, contradicting its corresponding valuation condition. Its order is e+3h, h≥0, and u,w have a common pole of order h (or are units when h=0). These statements also apply at parameter infinity. They prove the claim.

If k=deg(H)=0, then u,w are constant and v u³+(1−v)w³=1 forces u=w=1 and b=v. Suppose k=1. The unique common pole is rational; both functions have degree one, and x=u is a rational coordinate. The shared pole implies w=ax+b₀ with a,b₀∈Q, a nonzero.

Write z³=(b'−v)/(b−v). The weighted identities give
$$
 \frac{u'^3-1}{x^3-1}=z^3=
 \frac{w'^3-1}{w^3-1}.
$$
Use the smooth plane Fermat elliptic curve E given by y³=x³−1, with rational flex O=(1,0) as origin. Its deck transformation ρ(x,y)=(x,ωy) has exactly three fixed flexes, only O rational. On E the first equality defines a rational self-map (x,y)↦(u'(x),z(x)y). It is nonconstant because z is nonzero, and if u' were constant then the right coordinate would be constant on a geometrically connected curve, contradicting its nontrivial transformation under ρ. The self-map commutes with ρ and extends everywhere by smoothness. It fixes O since it is rational and O is the only rational fixed flex. Every Q-endomorphism of an elliptic curve is integer multiplication here (its period-lattice multiplier is rational). Thus it is [n] for some nonzero integer n. Doing the same in the rational coordinate w gives another nonzero integer m. Define the function
$$
 L_n(x)=y([n]Q)/y(Q),\qquad Q=(x,y)\in E.
$$
This descends to the x-line since numerator and denominator transform equally under ρ. We have z(x)=L_n(x)=L_m(ax+b₀).

Let κ(x,y)=(ωx,y). Both κ and ρ multiply the invariant differential dy/x² by ω. Thus τ=κρ⁻¹ is a translation; it commutes with ρ and has order three. Integer multiplication commutes with ρ and sends translation by τ to translation by its nth multiple. Consequently
$$
 [n]\kappa=\tau^n\rho[n]=\kappa^n\rho^{1-n}[n],
 \qquad L_n(\omega x)=\omega^{1-n}L_n(x).
$$
This works for both signs of n, so Lₙ(x)³ is invariant under x↦ωx for every n.

If z is constant then y([n]Q) is a nonzero constant times y(Q). Degrees of these meromorphic functions force n²=1. Multiplication by −1 is (x,y)↦(1/x,−y/x): it fixes O, is an involution, and acts as −1 on the tangent space. Its ratio L₋₁=−1/x is nonconstant. Therefore n=1, giving u'=x and b'=b, excluded.

For nonconstant z, the rational function z³ has two affine rotational symmetries over Q(ω), with centers 0 and −b₀/a. Indeed these come from writing it once as Lₙ(x)³ and again as Lₘ(ax+b₀)³. If the centers differ, composing one rotation with the inverse of the other produces a nonzero translation. A nonconstant rational function in characteristic zero cannot be invariant under such a translation: its finite map to the line has finite group of automorphisms. Hence b₀=0. But w=ax now gives
$$
 v=\frac{1-w^3}{x^3-w^3}=\frac{1-a^3x^3}{(1-a^3)x^3}.
$$
The case a³=1 contradicts the original identity with nonconstant x. Otherwise this rational function has degree three in x, contradicting that x is a degree-one parameter and v has degree two. This excludes k=1 and proves the theorem.
