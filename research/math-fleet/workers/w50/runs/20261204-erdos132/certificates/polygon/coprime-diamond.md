# Arbitrary cyclotomic multipliers for a five-term Laurent equation

Let n≥1, k≥2 and gcd(k,n)=1. Let A,B,C,E,H be nonzero complex numbers. There are at most 4k ordered pairs (x,y) of nth roots of unity satisfying

    F(x,y)=A+Bx+C/x+Ey+H/y=0.

This extends the W50 root worker's Galois-doubling argument to non-odd orders, using the projected resultant found independently by the W50 formal-next and open-frontier workers. The universal Beukers–Smyth estimate gives at most 44 without the coprimality hypothesis on k. Thus the minimum of 44 and 4 times the least prime not dividing n works. For an n divisible by two and coprime to three this gives twelve ordered pairs. For n odd the sharp eight-pair bound and a heptagonal witness are in odd-diamond-eight.md.

For any selected solutions the five monomial evaluation columns have entries in K=Q(ζₙ). If the vanishing-coefficient space has dimension at least two, the independent-equation argument in odd-diamond-eight.md bounds the number by four. In dimension one, scale A to one. The coefficients then lie in K, since the row-reduced linear system is over K. The automorphism σ sends ζₙ to ζₙᵏ. Abbreviate L=A+Bx+C/x, R=Ey, S=H/y, d=EH, so R+S=−L and RS=d. Applying σ gives

    D+λRᵏ+μSᵏ=0,

where D=σA+(σB)xᵏ+(σC)x⁻ᵏ, λ=(σE)/Eᵏ, μ=(σH)/Hᵏ. All primed coefficients are nonzero.

Let Tₖ(Z,d)=Rᵏ+Sᵏ and Uₖ₋₁(Z,d)=(Rᵏ−Sᵏ)/(R−S) as symmetric polynomials in Z=R+S and d=RS. Their common recurrence is Vⱼ=ZVⱼ₋₁−dVⱼ₋₂. Start T₀=2,T₁=Z,U₀=1,U₁=Z. Tₖ is monic in Z and has no degree k−1 term; Uₖ₋₁ is monic of degree k−1. They satisfy Tₖ²−(Z²−4d)Uₖ₋₁²=4dᵏ including R=S. Evaluate at Z=−L. If λ=μ the equation becomes D+λTₖ=0. The coefficient of xᵏ⁻¹ is (−1)ᵏ λ kABᵏ⁻¹≠0, so this Laurent polynomial has at most 2k nonzero roots. Each yields at most two solutions for y.

If λ≠μ define J=2D+(λ+μ)Tₖ and

    P=J²−(λ−μ)²Uₖ₋₁²(L²−4d).

It has Laurent width at most 4k. The quadratic factors x(L±2√d) have no common zero and at least one has a simple zero, since their discriminants differ by 8A√d≠0. Thus L²−4d is not a square in ℂ(x), and Uₖ₋₁ is not the zero rational function. Consequently P is nonzero. At any solution J=−(λ−μ)Uₖ₋₁(R−S). When Uₖ₋₁≠0, R−S is determined, hence so is y. At any solution with Uₖ₋₁=0, J also vanishes and that x is a root of multiplicity at least two of P. This accounts for both possible y. Multiplying P by x²ᵏ proves the 4k bound.

## Physical consequences

Use the unit regular polygon with vertices μₙ. Two noncentral observers p,q with |p|≠|q| have at most 4k ordered pairs of sites giving the same squared spoke distances. The equation has A=|p|²−|q|² and B,C,E,H nonzero. Distinct observers at the same radius are excluded because their constant vanishes.

For p≠0 with |p|≠1, there are at most 2k sites x of μₙ for which |x−p| equals an old chord. At such sites Z=2−|x−p|²=c+ux+v/x equals y+y⁻¹ for another y in μₙ, with c=1−|p|²≠0, u=conj(p)≠0, v=p. If fewer than three such x exist the bound holds. Otherwise three distinct x determine c,u,v over K: the evaluation matrix on 1,x,x⁻¹ is invertible by Vandermonde. Then Tₖ(c+ux+v/x,1)=σc+(σu)xᵏ+(σv)x⁻ᵏ. Its coefficient at xᵏ⁻¹ is kcuᵏ⁻¹≠0, so the degree after clearing x⁻ᵏ is ≤2k. This counts actual sites; each old chord has at most two spokes from p.

Finally if αX+β maps trace values X=x+x⁻¹ into trace values Y=y+y⁻¹, with αβ≠0, there are at most k distinct X. Two values establish α,β∈K. The polynomial Tₖ(αX+β,1)−σα·Tₖ(X,1)−σβ has degree ≤k, with coefficient kαᵏ⁻¹β at Xᵏ⁻¹ when k≥2 (for k=2 this is its linear coefficient). A zero translation is a separate case. An n coprime to 3 gives at most three common nontrivially translated axial trace values and at most six old-chord spoke sites for any nonunit noncentral observer.

The algebra above is an ordinary proof. The adjacent deterministic arithmetic check tests the two recurrence identities and leading/next-to-leading coefficients over Laurent polynomial rings for k≤16.

## Application to two full regular polygons and an exterior point

The W50 fleet-audit worker reduced one remaining case to μₘ∪aμₘ (|a|=1) and a noncentral observer p off the unit circle, with every p-spoke from μₘ lying either in the old μₘ chord palette or in the spoke palette of a. This paragraph uses that geometric covering hypothesis; it does not assert it for an arbitrary observer.

The first palette captures at most 2k actual sites and the second at most 4k (each individual site implies an ordered coincidence). Thus m≤6k. For odd m this gives m≤12, excluding odd 13 and 15 without any enumeration. For any m the unrestricted-order Beukers–Smyth bound of 44 ordered coincidences gives at most 23 actual old sites: zero distance is impossible, each possible target index occurs with its inverse except for the diameter index −1 when m is even, and that diameter is attained from at most two sites since the circles centred at 0 and p are distinct. In particular m≤23+44=67. Taking the minimum with the multiplier bound and checking all even m from 4 to 66 leaves exactly 4,6,8,10,12,14,16,18,24,30. These are necessary conditions. Existence at a surviving order needs separate geometry.
