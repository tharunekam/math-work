# Multiplicative residue losses without taking the full modulus

Let A be an n-site ordinary B₃ row of diameter R. Choose pairwise coprime moduli qⱼ≥2. Suppose every site in A belongs modulo qⱼ to a nonempty set Sⱼ of size sⱼ, or misses a cyclic interval Iⱼ after any prescribed unit multiplier, or both. For each j select the larger available nonnegative weight

    wⱼ = (qⱼ/sⱼ−1)³/(qⱼ−1)²   or   (|Iⱼ|/qⱼ)⁶/3888.

For every Q≥1 there is a denominator-truncated product estimate

    Σ_{J: ∏_{j∈J}qⱼ≤Q} ∏_{j∈J}wⱼ ≤ 6(Q²+6πR)/n³.                         (1)

The empty subset, of weight 1, is included. No bound on the product of all the moduli is required. Each support can also use any real or complex mean-zero local test g with constant value b on the sites, giving weight |b|⁶/‖ĝ‖_{6/5}⁶ provided this denominator is nonzero.

For the occupied-set weight take g=(q/s)1_S−1, of mean zero, value b=q/s−1 on the row, and squared L² norm b. If b=0 discard this coordinate. Hölder on the q−1 nontrivial frequencies gives ‖ĝ‖_{6/5}⁶≤(q−1)²b³. For a hole take g=1_I−|I|/q after composing with the chosen unit, and use the uniform Fourier bound 3888 from `SeparatedPrimeResidueSieve.md`.

For J form the product of its selected tests on ∏_{j∈J}Z/qⱼZ. By CRT this evaluates on the actual integer row, where it is identically ∏bⱼ. All its Fourier modes have a nonzero character at every coordinate in J. Its frequency set on the circle is disjoint from those for other subsets: the prime factors of each qⱼ are disjoint from every other coordinate's, and a nonzero residue character has denominator divisible by at least one of those prime factors. Finite Fourier inversion and Hölder therefore give

    Σ_{θ supported exactly on J} |n⁻¹Σ_a e(aθ)|⁶ ≥ ∏ wⱼ.

The empty set contributes the principal character's exact value 1. For the subsets counted in (1), all the resulting fractions have reduced denominator ≤Q, hence are Q⁻²-separated globally. Apply the direct separated-frequency sixth-moment bound from `SeparatedPrimeResidueSieve.md` to precisely their union. This proves (1). The proof also allows a family selected separately for each A or physical cutoff.

For n sites up to N, take Q=⌊√N⌋. If the host has gaps of a fixed fractional size δ at K primes ≤y, let r≤K satisfy yʳ≤Q and put w=δ⁶/3888. Then

    n³ [Σ_{j=0}^r binom(K,j)wʲ] ≤ 6(1+6π)N.                                 (2)

This excludes a positive critical lower density whenever the bracket diverges on a cofinal sequence, and forces zero upper critical density when it tends to infinity at every sufficiently late cutoff. With y=N^{1/(2r)} and r fixed, a common geometric hole in K drifting primes costs order Kʳ when K→∞, even if their full product vastly exceeds N. For primes through (log N)^a with a>1, a positive proportion of holes yields a power saving: if K≥(log N)^{a−o(1)}, take r=⌊log N/(2a loglog N)⌋. The lower bound binom(K,r)≥(K/r)^r gives n≤N^{(a+1)/(6a)+o(1)}. The exponent tends to 1/6 as a increases. The result concerns affine holes chosen independently for each modulus. A host restricted only by cardinalities sⱼ uses the first weights instead.

The physical cap and its finite consistency checks are in `SeparatedPrimeResidueSieve.md` and `verify_truncated_residue_sieve.py`. This is a paper proof; the earlier fully pinned integer lower product and fixed-period obstruction have separate receipts.
