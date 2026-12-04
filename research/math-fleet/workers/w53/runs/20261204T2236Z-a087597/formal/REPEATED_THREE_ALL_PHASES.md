# The length ratio tends to two for every repeated-three output family

Suppose m=T(n) is a positive triangular integer whose adjacent decimal difference D(m) equals T((10^k−1)/3), with k≥1. Let L be the decimal length of m. For every ε>0 there are only finitely many such pairs with L≥(2+ε)k. The target difference has length 2k−1, so L≥2k identically. In particular, along any unbounded sequence of solutions the ratio L/k tends to 2. This is a qualitative necessary condition on this prescribed output family. It neither produces an infinite sequence nor gives an effective final exception.

## From the Subspace Theorem to an affine progression

Suppose there are infinitely many exceptions for a fixed ε>0. The fixed-output finiteness theorem permits us to take k→∞. Choose a positive integer N large enough that 4(N+1)/(2N+1)<2+ε. Apply the S-unit approximation and the p-adic Subspace Theorem as in the first section of REPEATED_THREE_HIGHER_TERMS.md, using the remaining positive gap. The resulting infinite subsequence has fixed leading digit and length parity. With L=2s+r, it satisfies exactly

    Y=2n+1=Σ_{i=0}^N c_i 10^(e_i),     e_i=(1−2i)s+2ik,

for rational c_i fixed along the subsequence. The construction of this relation uses no 11-adic valuation assumption on the binomial coefficients. More explicitly, the independent local forms use the error form of the real Taylor expansion and the monomials at infinity, and all coordinate forms at 2 and 5. The expansion error is O_N(10^(k−s)+10^((2N+2)k−(2N+1)s)), exponentially small in k+s under the strict length hypothesis. All monomial coordinates are rational {2,5}-units. A rational relation without Y cannot occur: division by 10^s would give a nonzero polynomial vanishing at infinitely many 10^(2k−2s) tending to zero. The resulting rational coefficients and exponents can thus be fixed on an infinite subsequence.

Let J be the largest index with c_J≠0. Since s−k→∞, for i<J and c_i≠0,

    v₂(c_i10^(e_i))−v₂(c_J10^(e_J))
       =v₂(c_i)−v₂(c_J)+2(J−i)(s−k) → +∞.

For all large exceptions, the last term is therefore the unique term of minimum 2-adic valuation. The positive integer Y is odd, so e_J=−v₂(c_J) is a fixed integer. The case J=0 would make s fixed, impossible. All solutions are on the integer line

    (2J−1)s−2Jk=v₂(c_J).

Pick one solution (s₀,k₀). Since 2J and 2J−1 are coprime, every further solution has k=k₀+(2J−1)ℓ and s=s₀+2Jℓ. We may take infinitely many nonnegative ℓ. Substitution gives

    e_i=(1−2i)s₀+2ik₀+2(J−i)ℓ      (0≤i≤J).

All exponents 2(J−i) are nonnegative. Thus Y, and hence n=(Y−1)/2, agrees on the infinite subsequence with a single rational polynomial evaluated at 10^ℓ. The required output parameter simultaneously satisfies k=(2J−1)ℓ+k₀.

The separately proved arithmetic-progression input theorem excludes exactly this possibility for every rational polynomial, every fixed positive integer slope of k, and every integer offset. This contradiction completes the all-phase bound. The contribution of oddness here is to fix the last exponent exactly. The root's 2-adic argument works even where multiple high-order binomial coefficients have a common 11-adic valuation.

## Independent review of the progression theorem used in the final step

Source: ../repeated-three-output/ARITHMETIC_PROGRESSION_INPUTS.md, SHA256 bc835bfc2c1ebf904fe076299f66c1fcc9d53cab9845cb0f0aa143bb9afb569c, by the inverse-output researcher. Its coefficient comparison forces the polynomial centered index on an affine scale to be the polynomial part of a binomial square root; the remaining real error tends to zero. Because its values are odd integers, this polynomial must have a nonzero constant term. When that term occurs at binomial order one, its 11-adic valuation is −1 while the other term is an 11-adic unit. For order J≥2, the Catalan bound Cat_(J−1)≤4^(J−1)<11^(J−1) forces the constant term of the centered index to have 11-adic valuation at most −2.

After the square and the subtraction of one, the limiting constant M(0) of the input thus has denominator q·11^E with q|9 and E≥4. Integrality at 2 and 5 follows by convergence of the polynomial's values; the only other possible denominator prime is 3 with exponent at most two. The compatible low base-ten digits of this rational number are given by the division recurrence from the cited manuscript. Its numerator states eventually lie strictly between −q·11^E and zero and traverse a complete fixed residue class modulo 11q when sampled every two steps: 100≡1 modulo 11q and its order modulo 11^E is 11^(E−1), by binomial induction. A multiple of 100 in the needed residue class exists in that interval by CRT, since 11^E>1100 for E≥3. The resulting two adjacent zero digits contradict the arbitrarily long final sequence of output ones. I checked the denominator bounds, endpoint of the negative-remainder interval, and cardinality of the multiplicative subgroup. The independently proved progression exclusion fits the uniquely determined polynomial and integer slope above.
