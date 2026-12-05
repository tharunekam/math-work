# Primitive free coefficients for divisible-input exclusions

For all sufficiently large positive Pell parameters t, every positive integral input point in the specialized generic rank-three group Γₜ has primitive free coefficients. In particular no such point is a multiple nP with P in Γₜ and n≥2. This theorem is asymptotic in the parameter, with no bound on the height of the point. It does not classify integral points outside Γₜ.

## A real expansion in the original coordinate

Write A=bc, B=b+c+bc and C=1+b+c. Dividing the ordinate by √A over the reals gives a monic equation with the original x-coordinate. Set δ=B/(3A) and X=x+δ. The short equation has quadratic-free coefficient a=C/A−3δ² and constant coefficient d=1/A−δ C/A+2δ³. As t increases, (a,d) tends to (−1/3,2/27), and

    δ=1/3+1/(36t)+O(t⁻²).

Write ℓ for the local real elliptic logarithm at infinity, with sign chosen for the ordinate. Uniformly for the bounded pair (a,d) near this limit,

    X(ℓ)=ℓ⁻²−aℓ²/5+O(ℓ⁴).

For a direct verification put q=X⁻¹ᐟ² on the positive real branch. Then ℓ=∫₀ᑫ(1+a u⁴+d u⁶)⁻¹ᐟ² du. This has expansion q−a q⁵/10+O(q⁷), with inverse q=ℓ+aℓ⁵/10+O(ℓ⁷), proving the displayed formula. The integrands and inverse maps are analytic on fixed neighborhoods of zero for all these bounded coefficients. The attainable limiting singularity of the cubic is away from its smooth point at infinity. The local logarithm is additive whenever the arguments stay in that neighborhood. Consequently X(nP)=X(nℓ) in this chart even as the parameter varies.

Four marks have x_P=k t+O(1), with k=1,4,(21−3√33)/2,(21+3√33)/2, all strictly between zero and twenty. For 3≤n≤C₀(log t)^(5/2) the argument nℓ tends uniformly to zero. Since ℓ²=1/(k t)+O(t⁻²), subtracting the two expansions yields

    n² x(nP)−x_P+(n²−1)/3
       = ((n⁴−1)/(15k)−(n²−1)/36)/t + O(n⁶/t²).

The leading coefficient is at least (n⁴−1)/1800 because n²+1≥10 and k≤20. The error is uniformly smaller in relative size by O(n²/t). Thus the displayed residual is strictly between 0 and 1/3 for all sufficiently large t. Its value would belong to (1/3)ℤ if x(nP) were integral.

For the quintic mark x_P=(16t²+20t+5)(144t³+276t²+157t+24), one has ℓ²=O(t⁻⁵). The same residual is now −(n²−1)/(36t)+O(n²/t²+n⁴/t⁵+n⁶/t¹⁰), strictly between −1/3 and zero uniformly. This excludes the fifth positive marked ray.

The remaining mark S has x=0. Translation by the two-torsion point at U=−b interchanges S with a sign of the mark Q at x=t, and interchanges x with (t−x)/(1+cx). This identity follows directly from the chord with the root and c=(t+1)b+1. For odd n the same translation interchanges their multiples up to sign. The estimate above gives x(nQ)≥t/(2n²) uniformly for large t. Hence x(nS)≤t/(c x(nQ))≤2n²/c<1, ruling out a positive integral input. Every finite rational double was already excluded on every fiber.

The previous height argument puts every possible divisible input on one of these six rays and makes its index at most C₀(log t)^(5/2). The real estimates therefore exclude all of them. If the free coefficients of an integral point had a common odd prime divisor, division in Γₜ by that prime would be possible even for its two-torsion translate. If all three free coefficients were even, the real-component and bad-prime tests exclude positive integrality. These implications prove primitivity. [Uniform height bound](DivisibleSections.md) · [Local components](ComponentObstruction.md)

The accompanying core Lean file checks the numerical margin, the integer gap and the two initial Laurent coefficient identities. A separate exact rational group-law replay checks the residual signs for all six marks and six odd indices on each of six fibers, for 216 exact comparisons. These computational checks support the arithmetic steps. The uniform real expansion and the applications of the height theorems above are mathematical proofs in prose.

    lean RealMultipleGap.lean
    python check_real_multiple_gap.py
