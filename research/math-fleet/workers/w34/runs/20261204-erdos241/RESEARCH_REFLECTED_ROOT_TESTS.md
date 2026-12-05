# Exact limits of two tests involving reflected roots

Worker w34, Erdős 241. This written supplement records a finite coefficient bound for actual integer masks and a stationary moment realization. The sharp interval upper bound remains open.

## A separation bound for the nonreciprocal part of a mask

Let P be a normalized B3 binary mask of degree d with m nonzero coefficients and both end coefficients 1. In the setting of RESEARCH_IRREDUCIBLE_MASK_FACTOR.md, let F be its sole irreducible nonreciprocal factor, monic and with degree D. Write P*(X)=X^d P(1/X). F does not divide P*, so the resultant of F and P* is a nonzero integer. For all roots α of F,

    |P*(α)| ≤ m max(1,|α|)^d.

Suppose s distinct F-roots α are within ε/d of a root γ of P* and both have |log modulus|≤K/d, with K≥0 and ε>0. The partners need not be distinct. Every segment joining α to γ lies in the closed disk of radius exp(K/d), and the derivative of each degree-k monomial there is at most k exp(K) for 1≤k≤d. Thus

    |P*(α)| = |P*(α)−P*(γ)| ≤ m exp(K) ε.

Multiplying over all F-roots, using the monicity of F and the product formula for the resultant, gives

    1 ≤ |Res(F,P*)| ≤ m^D M(F)^d (exp(K) ε)^s
                     ≤ m^(D+d/2) (exp(K) ε)^s.

Here M is Mahler measure. Every monic integral cofactor has M≥1, so M(F)≤M(P), and M(P)≤||P||₂=√m by Jensen on the unit circle. This proof involves the raw binary coefficients of P*, even if a factor has much larger coefficients. It removes a degree-dependent Vandermonde factor from a direct discriminant estimate. In particular (s/d) log(1/(exp(K)ε))≤(3/2)log m. For any fixed positive fraction s/d and fixed K it excludes distances d⁻¹ times a quantity smaller than every fixed inverse power of m. The conditional common-zero theorem forces d⁻¹o(1) without such a rate, which is compatible with the bound.

## A stationary process with the exact principal-reserved sixth law and real zeros

This refines the fourth-moment example in RESEARCH_CORE_SIDEBANDS_AND_DEPENDENCE.md, §4. Take I=[−1/2,1/2], μ uniform there and λ=2. Let U be uniform on [0,1] and let the independent complex symbols ξ_n, n∈ℤ, equal 0 with probability 1/2 or √2 times an independent uniform circle phase with probability 1/2. They are independent of U. For f∈L²(I) put v_f(t)=∫_I f(x) exp(2πitx)dx and

    W_f(t)=Σ_n ξ_n v_f(t−n−U).

Conditioned on U the series converges in probability L², and Parseval for the shifted orthonormal exponential basis gives the deterministic covariance of the filtered fields. The iid circular symbols have squared, fourth and sixth modulus moments 1,2,4. Consequently every degree-four mixed moment agrees with proper Gaussian Wick. At degree (3,3), independence of indices and the fourth moment give the Gaussian mixed expression minus twice the contribution with all six indices equal; 4−3!=−2. The latter contribution equals 2Σ_n times the products of the relevant three v-functions and three conjugates at the common shift n+U. Finite truncation and the uniform sixth-moment estimate ||Σc_n ξ_n||₆ ≤ 6^(1/6)||c||₂ justify convergence of all these identities for square-summable coefficient sequences. One may prove the estimate directly by the same Wick comparison for a single finite scalar combination. Absolute integrability when averaging the diagonal follows from Hölder and ∫|v_f|⁶≤||v_f||∞⁴||v_f||₂²≤||f||₂⁶. Averaging U replaces the sum by the corresponding whole real-line integral. Therefore all joint balanced sixth moments equal their Gaussian Wick values minus precisely the full principal contribution with λ=2, for all deterministic filters and times. The circular unbalanced moments vanish.

Translation of all times shifts U modulo one and reindexes the iid symbols, so the law is stationary. The smooth band-limited path representative follows from local mean-square Sobolev derivative bounds, or the spectral realization by the random symbols. At the shifted lattice n+U, the unfiltered path W_1(n+U)=ξ_n by orthogonality, simultaneously for every n. For the evaluation at the random lattice one may condition on U, apply the continuous path version to each of the countably many now fixed times, and remove the conditioning. The strong law gives density 1/2 of real zeros among these sampling nodes. These zeros are common to W_1 and its reflected conjugate.

The uniform spatial law has signed triple density at most 3/4 and satisfies λh≤2 at λ=2. It has λh<2 on the core, so this model does not satisfy the central cubic projection required at White saturation. It establishes feasibility above cubic coefficient one of the exact mixed degree-six law, signed density cap and a positive density of common zeros taken together. It constructs neither an integer B3 mask nor a stationary model at the scalar threshold.
