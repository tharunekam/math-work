# Pointwise multiplicative independence with prescribed local and index conditions

Let M≥2 be even. For each n under consideration assume there is an admissible pair (s₀,t₀) for which r₀=n−F_(s₀)−F_(t₀)² is odd and coprime to M. Only the residue of n modulo M matters for this condition. Let T be a common multiple of 3 and a return period of the Fibonacci pair modulo M. Fix 0<ε≤1 and a total degree budget d. As n grows, put

h = floor((ε log₂ n/(32T))^(1/3)).

For every sufficiently large such n, even after deleting the zero sets of any list of nonzero real bivariate polynomials in the indices with sum of degrees at most d, one obtains m≥h²−dh **distinct, odd, positive residuals** rᵢ=n−F_s−F_t², all coprime to M. The polynomials can depend on n. Each residual is n−O(2^(16Th)). There are **pairwise coprime integers** uᵢ|rᵢ with uᵢ≥n^(1−ε). In addition each rᵢ has a prime qᵢ outside M at which its valuation strictly exceeds the sum of the valuations of all the other selected residuals. Therefore these m residuals are multiplicatively independent even modulo the group of rational numbers supported on the primes of M. These statements apply to every sufficiently large integer with M=2: choose (s₀,t₀)=(2,3) on even inputs and (2,2) on odd inputs.

## Explicit grid and local support

Take h linear indices in the original s₀ residue class modulo T, starting in [2,T+1] with successive difference T. Their maximum is ≤Th+1. Take h squared indices in the original t₀ residue class, starting in [Th+3,Th+T+2] with the same difference T. Their maximum is ≤2Th+2. Thus all h² pairs retain the parity and the unit condition of the seed. The shifts in any fixed squared row are strictly increasing. Consecutive square levels differ by more than the largest linear summand: for t≥3, F_(t+1)²−F_t²=F_(t−1)(F_(t+1)+F_t)>F_t, and the first chosen t exceeds the maximum s. Hence all h² shifts are distinct. By F_j≤2^j they are bounded by S=2^(16Th).

A polynomial of total degree e vanishes on at most eh points of a product of two h-element index sets. For example, write it as a polynomial of degree ℓ in the second variable. The leading coefficient has degree at most e−ℓ, so at most e−ℓ of the first coordinates contribute an entire row, and at most ℓ points remain from each other row. The union bound gives m≥h²−dh without assumptions on coefficient size or the positions of the curves.

## Coprime divisors and valuation dominance

Write the remaining shifts as distinct xᵢ. Set Cᵢ=∏_{j≠i}|xᵢ−xⱼ| and uᵢ=rᵢ/gcd(rᵢ,Cᵢ). We have S^(h²)≤n^(ε/2), Cᵢ≤S^(m−1), and rᵢ≥n−S≥n/2. For n sufficiently large, uᵢ≥n^(1−ε/2)/2≥n^(1−ε), and the former bound also tends to infinity when ε=1.

If q|uᵢ, then v_q(rᵢ)>v_q(Cᵢ). For each j≠i this rules out v_q(rⱼ)≥v_q(rᵢ), since q^v_q(rᵢ) would then divide |rᵢ−rⱼ|. Consequently v_q(|xᵢ−xⱼ|)=v_q(rⱼ) for every j≠i, and v_q(rᵢ)>Σ_{j≠i}v_q(rⱼ). The same q cannot divide another uⱼ. Choose qᵢ|uᵢ; it is outside M and the chosen primes are distinct. If ∏ᵢrᵢ^bᵢ were an M-supported rational with a nonzero integer exponent, choose i maximizing |bᵢ|. The qᵢ-valuation of the i-th factor has greater absolute value than the sum of the absolute values of the other contributions, contrary to the total valuation zero.

This refines the unfiltered pointwise independence argument by retaining arbitrary supported modulus data, moving bounded-degree exclusions, pairwise-coprime divisors of nearly full size, and independence modulo prescribed prime factors. It supplies distinct divisors of actual candidates. Establishing that one complete residual is a prime still requires a further argument.
