# A pairwise certificate for natural density zero

Fix finitely many distinct moduli qᵢ and residues aᵢ, and choose x uniformly modulo their least common multiple L. Write H(x) for the number of satisfied congruences. The mean is S=Σᵢ 1/qᵢ. The second moment is

    M₂ = S + 2 Σ_{i<j, aᵢ ≡ aⱼ (mod gcd(qᵢ,qⱼ))} gcd(qᵢ,qⱼ)/(qᵢqⱼ).

This is an exact Chinese-remainder count, including noncoprime moduli. The periodic survivor fraction is at most 1−S²/M₂. Indeed, the square (M₂−S H(x))² equals M₂² on the uncovered points. Sum over the period, expand and cancel M₂. This is the classical second-moment method, here expressed as a certificate computable from modulus pairs. The thresholded finite sieve agrees with the periodic one after the largest modulus.

Order the congruences by modulus. For the i-th one set

    Lᵢ(a) = Σ_{j<i, a ≡ aⱼ (mod gcd(qᵢ,qⱼ))} gcd(qᵢ,qⱼ)/qⱼ.

Averaging Lᵢ over the qᵢ residues gives Sᵢ₋₁. The exact variance is Σᵢ (1/qᵢ)(1−1/qᵢ) + 2 Σᵢ (Lᵢ(aᵢ)−Sᵢ₋₁)/qᵢ. Consequently, if Sₙ tends to infinity and the positive cumulative excess in the second term is o(Sₙ²) along a subsequence, the periodic survivor fractions tend to zero. Every infinite delayed survivor set is contained in each delayed prefix survivor set, so its upper natural density, and hence its logarithmic density, are zero.

For any increasing sequence of moduli with divergent reciprocal sum, a deterministic residue choice with this certificate can be constructed without listing the L residue classes. At every stage choose any minimizing residue for Lᵢ. The centered cross term is then nonpositive. This gives variance at most Sₙ and periodic survivor fraction at most 1/(1+Sₙ). The same argument can be used in a fixed residue class b modulo d when each qᵢ is divisible by d: write x=d y+b and qᵢ=d nᵢ. The activation test x≥qᵢ is exactly y≥nᵢ for 0≤b<d. Choosing the labels as b+d times the quotient residues covers almost all of that class and leaves the others untouched.

For the unrestricted root the labels are given. Bounding the centered cross term is an additional condition, and natural density zero is only one possible outcome. All-zero residues on an all-even family, for instance, leave at least the odd integers. The finite enumeration checks the moment formula and bound against exact period counts for every residue assignment on five small lists of moduli.
