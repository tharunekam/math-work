# A logarithmic dependence of the square-sum exponent on the modulus

The fixed-modulus distribution formula in DISTRIBUTION.md holds with an exponent δ_m ≥ c/(7+ceil(log₁₀m)) for an absolute c>0 and m>1 coprime to ten. The implied constant in the counting estimate may still depend on m and on the chosen arithmetic progression. This distinction matters for sieves with a growing modulus.

In the three-free-digit calculation a block starting at decimal position a has alternating product e(−2h10^a/m), where 0<h<m. Write ξ_a for the distance of 2h10^a/m from the nearest integer. It is at least 1/m because 2·10^a is a unit modulo m. If ξ_a<1/20 then ξ_(a+1)=10ξ_a by taking the nearest integer after multiplication by ten. Thus every interval of L₀=ceil(log₁₀m)+1 positions contains an a with ξ_a≥1/20. Otherwise the final distance would be at least 10^(L₀−1)/m≥1.

Divide the random input digits into full blocks of L=L₀+6 positions. In the first L₀ positions of each block choose such an a, allowing for the initial decimal shift. Leave the three digits starting at a free and fix all other digits. Each free triple is followed by at least four fixed positions before the next free triple. Therefore every local five-digit window intersects at most one free triple, exactly as in the original proof. The linear twist and digit weights factor conditionally. At each triple the same four quotient choices now give a modulus contraction of at least the fixed amount sin²(π/20)/2000. With r=1−sin²(π/20)/2000 and g=−log₁₀r>0 this gives

    |10^(−λ) Σ_(u<10^λ) e(hF(u·10^α)/m − θu)| ≤ r^floor(λ/L),

uniformly in the digit shift, linear twist, nonzero character and modulus. The Fourier-decay function of Definition 7.2 can be taken as γ(z)=g floor(z/L). The carry exponent is η=1.

In [Adamczewski–Drmota–Müllner, Theorem 8.5](https://doi.org/10.1090/tran/8476), the argument of γ is (6/100)log₁₀x+O(1), and the exponent of the base-10 decay is ηγ/56. Substituting the last formula and absorbing the fixed logarithmic losses, including those from the leading-digit intervals, permits the explicit choice δ_m=g/(2500L). Fourier inversion gives the progression formula from DISTRIBUTION.md with this exponent. The theorem's stated implied constant depends on f, so this argument alone does not warrant substituting moduli m that grow with the sample size.
