# Two small-prime tests for a fixed input on the 7 modulo 8 stratum

Let the given integer n be 7 modulo 8. The three possible restricted offsets are
S = 9ᵇ + 25ᵈ, 4·9ᵇ + 25ᵈ, and 9ᵇ + 4·25ᵈ, with b,d nonnegative.
Their exhaustiveness is the earlier theorem [seven_mod_eight_iff](../../math-fleet/workers/w105/primitive/SevenModEight.lean).
Discard S > n. For the first shape set R = n−S, and for the other two set R = (n−S)/2.
In each case R is a positive integer equal to 1 modulo 4. The fixed pair succeeds precisely when R is a sum of two squares. Indeed multiplication by 2 preserves and reflects the two-square property by the prime-factor characterization.

**Fixed-offset criterion.** The pair fails if and only if there are distinct primes p < q, both 3 modulo 4, that have odd valuations in R. Both are coprime to n. The smaller one satisfies p(p+4) ≤ R. Equivalently the pair succeeds if every prime p ≡ 3 modulo 4 with p ∤ n and p(p+4) ≤ R has even valuation in R.

**Proof.** If a prime p ≡ 3 modulo 4 divides either offset square sum, it divides both of its square roots, since −1 is a nonsquare in that prime field. Its second root is a product of powers of 2 and 5. Thus p divides no such offset. In particular p cannot divide both n and its residual (the normalization divides only by 2).

By the two-square theorem, failure supplies an inert prime p of odd valuation. Remove its entire prime power from R. The resulting cofactor is 3 modulo 4 and is consequently not a sum of two squares. A second application of the two-square theorem gives an inert prime q of odd valuation in that cofactor. The removed prime does not divide the cofactor, so p and q are distinct and q keeps its valuation in R. Order them increasingly. Their product divides the positive integer R. Since their difference is a positive multiple of four, the asserted bound follows. In the other direction even one inert prime of odd valuation precludes a norm.

**A sharp terminal interval.** Let P < Q be the first two primes congruent to 3 modulo 4 which do not divide the input n. Every feasible pure offset strictly greater than n−PQ succeeds. Every feasible mixed offset strictly greater than n−2PQ succeeds. If a pair failed, R would have to be at least PQ by the criterion. The strict inequality is necessary in both statements. For any b,d, take n = S+21 for a pure offset or n = S+42 for a mixed offset. Then n ≡ 7 modulo 8, neither 3 nor 7 divides n, and R = 21 = 3·7 rules out that exact pair. Other offsets for this input can still succeed.

**A decision for the given input.** Enumerate only powers with S ≤ n. Test R using the primes through the quadratic cutoff above. A surviving pair certifies existence of ordinary free square roots by the two-square theorem. A certificate of nonexistence must cover all three shapes and exhibit a failed valuation for each feasible pair. The criterion does not show that a pair survives for every n. The companion program tests this equivalence against direct generation of binary norms and direct enumeration of the unrestricted dyadic exponents.
