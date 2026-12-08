# A fixed-input sieve with residual 1 modulo 4

**Formal verification.** Both counts are now checked at the given input: [6t²](../../../lemmas/SunParitySieveCount.lean) and [27t²](../../../lemmas/SunParitySieveMany.lean). The [final independent receipt](../../../verification/pointwise-representability/parity-twenty-seven.json) checks the original dependency objects and eight public declarations.

Let n>1 with 4∤n. Write the restricted offset as α9ᵇ+β25ᵈ and choose the coefficients below. Each coefficient is the square of an allowed binary factor.

| n modulo 4 | α | β |
|---|---:|---:|
| 1 | 4 | 4 |
| 2 | 4 | 1 |
| 3 | 1 | 1 |

**Theorem.** For every positive integer t with n>(α+β)9^(43t+1), there are at least 6t² distinct positive residuals r=n−α9ᵇ−β25ᵈ, with t+2≤b≤43t+1, 0≤d<27t, such that r≡1 modulo 4 and no prime congruent to 3 modulo 4 through 59 has odd valuation in r. If n≢1 modulo 3, the count is at least 27t². Thus n>8·9^(43t+1) suffices uniformly.

**Proof.** Partition the b-range into t blocks of 42, beginning at t+2. Partition the d-range into 3t blocks of nine. In any resulting cell choose d first. Since 25 modulo 27 has order nine, its powers in the block run through the nine residues congruent to 1 modulo 3. Multiplication by β=1 or 4 permutes them. Since b≥2, α9ᵇ vanishes modulo 27. If n≢1 modulo 3, all nine d give 3∤r. If n≡1 modulo 3, the nine values of r modulo 27 are precisely the multiples of 3; two, 9 and 18, give v₃(r)=2.

For each selected d, put Y=β25ᵈ. For each p in {7,11,19,23,31,43,47,59}, the disallowed b positions solve 9ᵇ≡(n−Y)α⁻¹ modulo p. The maximal multiplicities of one residue in 42 consecutive powers are respectively 14,9,5,4,3,2,2,2. Shifting the start permutes the residue classes, as do the units α. These eight maxima sum to 41. Hence at least one b in that block evades all eight primes at once. The attached short verifier independently exhausts the residue tables and window starts. This argument applies to every n, without imposing independence of the eight responses.

Distinct selected pairs have distinct offsets. For (α,β)=(4,4) cancel the common coefficient. For the other two cases β=1, and equality of two offsets implies 25ᵈ≡25ᵈ′ modulo 3^(2t+3), because both powers of 9 have exponent b≥t+2. The same reasoning holds after cancellation in the first case. The order of 25 modulo 3^(2t+3) is 3^(2t+2): for h>0, v₃(25ʰ−1)=1+v₃(h), by LTE or the prior checked order lemma. Since 27t≤3^(2t+2) and both exponents d,d′ are below 27t, d=d′. Cancelling the other coordinate now gives b=b′. Counting one exponent pair per selected column per cell proves the claimed count.

The largest powers obey 9ᵇ≤9^(43t+1) and 25ᵈ≤25^(27t)≤9^(43t), since 25²⁷≤9⁴³. The size hypothesis gives positive residuals. Finally 9ᵇ and 25ᵈ are both 1 modulo 4, and the coefficient table gives r≡1 modulo 4 for every pair.

Any residual in this theorem that fails the two-square criterion must have an even, positive number of distinct inert primes of odd valuation, all strictly above 59. For example, at least two such primes are needed, their product divides r, and the smaller is strictly below √r. Nothing in the counting argument proves that some residual has no such pair.
