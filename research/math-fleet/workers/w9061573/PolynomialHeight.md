# A logarithmic lower bound at polynomial lift height

Take an exact coherent family and write δ for its limiting periodic survivor density. Let c_j be signed representatives for all moduli through 2^j, and assume

    γ = max(1, limsup_{j→∞} log₂(2+|c_j|)/j) < ∞.

Then the original survivor set has lower logarithmic density at least δ/γ. Its upper logarithmic density is at most δ by finite-prefix comparison. In particular γ=1 forces existence with the exact density. The statement concerns actual counting averages of this one fixed family. No uniform rate for the multiples theorem is required.

Write β=1−δ, let M be its unshifted multiples set, and use the annulus I_j=(2^{j−1},2^j]. Fix λ>γ and a real number b>λ+1. For all sufficiently large j, whenever the next change c_ℓ≠c_{ℓ−1} occurs at j<ℓ≤bj, the whole prefix through 2^j consists of divisors of a nonzero integer of size at most 2^{O_{b,γ}(j)}. The divisor bound τ(t)≪_ε t^ε therefore implies that prefix has at most 2^{j/(4λ)} moduli, for large j. Compare on I_j using c_{⌊j/(2λ)⌋}. Its height is at most 2^{j/2+o(j)}, and all exceptional moduli exceed 2^{⌊j/(2λ)⌋}. Both the normalized displacement and the exceptional reciprocal sum tend to zero. Formula (1) of MovingCenters.md yields

    ∑_{n∈I_j∩B} 1/n ≤ ∑_{n∈I_j∩M} 1/n + o(1),                      (A)

uniformly on these indices.

If there is no change between indices ⌊j/λ⌋ and j, the exact center c_{⌊j/λ⌋} works on I_j. Its height is ≤2^{(γ/λ+o(1))j}=o(2^j). Thus (A) holds on these indices too. Call the other indices exceptional. A finite number of beginning indices has no effect. For each exception its most recent change k satisfies k≤j<λk (because k>⌊j/λ⌋), and the next change is later than bj. If there is no next change use infinity. Thus for each represented k the exceptional indices form a single integer interval

    k ≤ j < min(λk, nextChange(k)/b),

where a harmless endpoint inclusion only arises at integral endpoints. Distinct represented k grow by a factor strictly greater than b. For any cutoff J, let k_* be the largest represented k≤J and let e denote the end of its exceptional interval truncated at J. Earlier represented k satisfy ∑_{k<k_*} k ≤ k_* /(b−1); there are O_b(log(2J)) such changes. Their total intervals have length at most (λ−1)k_*/(b−1)+O_b(log(2J)). The last interval has length at most (1−1/λ)e+O(1), because e≤λ k_*. Since e,k_*≤J, the upper fraction of exceptional indices is bounded by

    limsup_{J→∞} #{j≤J exceptional}/J ≤ 1−1/λ+(λ−1)/(b−1).         (B)

Davenport–Erdős gives H_M(2^t)=βt log 2+o(t). Consequently the total M mass on the exceptional windows up to J equals β log 2 times the number of their dyadic indices, plus o(J). To check this last assertion, telescope separately on each of the geometrically separated intervals. The sum of all their endpoint indices is O_{λ,b}(J); for any fixed ε>0 the sum of the endpoint errors above a fixed cutoff is at most ε times this sum, while the finitely many earlier errors give O_ε(1). Let ε tend to zero. The full integer harmonic mass on the same windows is log 2 times their number plus O(1), by summing the elementary dyadic remainders O(2^{-j}).

On nonexceptional windows use (A). On exceptional windows B can occupy at most all integers. Subtracting M and summing therefore yields

    limsup H_B(2^J)/(J log 2) ≤ β + (1−β)[1−1/λ+(λ−1)/(b−1)].

First let b tend to infinity, then λ decrease to γ. This gives upper logarithmic density at most 1−δ/γ for B, as asserted. Integer cutoffs between powers of two cost O(1) harmonic mass. For the finite-prefix estimate in the other direction, the periodic deleted union for any fixed prefix has exactly the corresponding multiples density by translation. Activation affects finitely many points; the resulting lower bound for B increases to β.
