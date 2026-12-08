# A fixed eight-prime-factor alternative on a positive fraction of original square-exception inputs

For a positive fraction of the prime roots X<m≤2X, a positive fraction of their distinct eligible original offsets u have an admissible competing residual r=m²+u−F_s−F_t², different from m² and strictly between its adjacent squares, that is squarefree and has **at most eight prime factors**. Every one of its prime factors exceeds X^(1/30). The private-factor conclusion in 4e51ec193b4f074e44fffdafb2c8a8e3d7c869ab also applies. This sharpens that paper's explicit 17-factor bound, at a different implied lower cutoff. There is no claim here of a prime witness or of eight factors on a density-one set.

## The uniform one-candidate weighted sieve

Fix a supplied pair I,J and a competing pair in the separated baseline cylinder of b932d3b5f1fd36287ae9bb9f4565a4df2720affa. Write d=(F_s+F_t²)−(F_I+F_J²)≠0, with |d|=O(X), and take the sequence of positive integers m²−d as m runs over primes in (X,2X] coprime to d. Removing m|d costs O(1) prime roots uniformly. Put M equal to the cardinality of this sequence, so M≍X/log X. The baseline condition forces d divisible by each small protected prime. Take the sieving primes coprime to d; every term is coprime to d. At a sieving prime q the local divisor density is the number ν(q) of solutions in the nonzero residue classes of m to m²≡d modulo q, divided by q−1. There are at most two. The parameter κ=2 and an absolute dimension constant work uniformly, by the reciprocal product estimate used in the seventeen-factor proof.

We apply the Diamond–Halberstam weighted sieve, in the form of Lemmas 2.5 and 2.6 of *The sum of a prime power and an almost prime*. Its other hypotheses are as follows.

* Level τ=1/2 is available with a logarithmic loss in the modulus cutoff, by Bombieri–Vinogradov and the Cauchy–Schwarz divisor-weight argument already given in 2c77d537fd39d6e08efc7c95f9374808e26a24ac. At this larger level d'≤M^(1/2)/(log M)^B the crude interval Brun–Titchmarsh bound still gives O(X/(φ(d')log X)). Removing the O(1) root primes dividing the displacement changes any joint residue-class count by O(1) and the nominal main term by O(1), which costs at most D(log D)^C in the weighted sum, negligible. Constants are uniform in the displacement.
* The square-divisor sum over z≤q<y is O(X/z+y)=O(M log M/z+y) for all 2≤z<y. In each unit residue the quadratic is nonsingular, so at most two classes lift to q². All sieving primes are odd. For q where m=q the congruence is impossible, since q∤d. Counting ordinary integers per class gives the stated bound even for q larger than X.
* Set μ₀=401/100. Then M^(τμ₀)=M^2.005 dominates all m²−d≤O(X²) as X grows. The hypotheses on positivity and on divisors outside the sieving set have already been checked.

With the notation of the cited lemmas choose ξ=5, ζ=47/100, τv=ξ+ξ/ζ−1 and τu=1+ζ−ζ/ξ. Thus v=1376/47 and u=344/125. The conditions u>1/τ, v>u, τv>β₂ hold. The weighted sieve threshold is bounded above by

    (1+ζ)μ₀−1−2 − (μ₀−2)ζ/ξ
        + [2+ζ(1−f₂(ξ)/f₂(ξ+ξ/ζ−1))] log(ξ/ζ).

## An explicit bound below eight without tabulated differential-integral values

The two-dimensional DHR sifting limit satisfies 4<β₂<4.27. In the standard DHR normalization, F₂(t)=1/σ₂(t) for t≤α₂ with α₂>β₂. The function t⁻²σ₂(t) starts at 1/(8 exp(2γ)) and is nonincreasing, by its delay differential equation. Therefore F₂(t)≥8 exp(2γ)/t²>25/t² for 0<t≤4. At 4.27≤s≤5, the lower sieve equation gives

    (s²f₂(s))' = 2s F₂(s−1) ≥ 50s/(s−1)².

Starting with f₂(4.27)≥0 and integrating to 5 yields

    f₂(5) ≥ 2[log(4/3.27)+1/3.27−1/4] > 0.514629.

The other f₂ value in the threshold denominator is positive and at most one. Substitution in the displayed threshold gives an upper bound less than **7.974072**, strictly below eight. The accompanying standalone checker uses only rational arithmetic: it bounds γ below by H_128−log(129), bounds exp(1.14) below by a finite Taylor sum, and encloses both logarithms via their atanh series with a geometric rational remainder. This calculation avoids the different values of ξ printed in the prose and the second table of the reference. It uses only the published rough bounds on β₂ and the defining DHR differential equations.

The weighted sieve therefore counts at least c M V_d(M^(1/v)) values m²−d whose smallest prime factor is at least M^(1/v) and whose number of prime factors, counted with multiplicity, is at most eight. Here V_d is the product of one-prime survival probabilities. Since 1/v=47/1376>1/30 and M≍X/log X, these factors exceed X^(1/30) for large X. A threshold that lands on a prime can be adjusted by an infinitesimal convention or by using the fixed strictly smaller power in the conclusion.

## From individual polynomials to original offsets

For fixed original indices give each qualifying candidate in the baseline cylinder weight 1/V_d(M_d^(1/v)), divide the sum by the entire rectangle size, and omit its single possible d=0. The subscript on M accounts for the O(1) candidate-dependent omissions. These cutoffs are all (π(2X)−π(X)+O(1))^(1/v), so their local products are within fixed factors of the common product at z_*=(π(2X)−π(X))^(1/v). The last lower sieve estimate shows the weighted sum has mean at least an absolute positive constant over actual primes m.

The second moment is bounded by a constant. Indeed all qualifying pairs must survive through X^(1/30); upper-bound both events by survival through X^(1/3000). Mertens bounds the ratio of the single normalizers between these fixed-power cutoffs uniformly. Apply the dimension-four upper combinatorial sieve for the union of the two lists at the smaller cutoff. The normalized independent-unit pair sum over distinct competing shifts is bounded by Fibonacci collisions through (log X)² and by the large prime divisors of the nonzero differences thereafter. The diagonal contributes O((log z_*)²/(log X)²)=O(1). These are exactly the estimates of the subpower paper, which do not require a vanishing diagonal when one needs only positivity by the second-moment inequality. The weighted Bombieri–Vinogradov error survives all normalizers. Thus a fixed positive fraction of root primes have at least one qualifying alternative for each supplied pair in the common eligible original rectangle.

Except on o(1) root primes every large prime factor above (log X)^10 is squarefree and private across the complete displacement dictionary by 4e51ec193b4f074e44fffdafb2c8a8e3d7c869ab. Subtracting these exceptional roots preserves the positive bound. Averaging over the separated eligible original rectangle, which contributes ≫(log X)² distinct offsets to each m while the entire shell has O((log X)²), gives the asserted positive fraction of both roots and offsets. Every alternative is an original admissible Fibonacci sum with the required parity and adjacent-square inequalities.

## Sources and status

The general weighted sieve and parameterization are in *The sum of a prime power and an almost prime*, Lemmas 2.5–2.6, equations (2.5)–(2.9), https://doi.org/10.1515/forum-2025-0172 . The defining DHR system and α>β can also be read in A. Booker and T. Browning, *Square-free values of reducible polynomials*, Section 3, https://arxiv.org/pdf/1511.00601 . The cited paper itself obtains eight factors for a related family of single polynomials; here the original positive-density two-index shell, dyadic roots, private squarefree factors and exact numeric estimate are obtained with the stated uniform hypotheses. This is a mathematical proof and accompanying rational computation. The registered unrestricted Lean theorem is open.
