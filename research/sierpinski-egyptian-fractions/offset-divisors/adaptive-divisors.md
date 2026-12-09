# Factor support forced by the registered adaptive test

For the registered Sierpiński progression p≡1 mod 278460, write p=60k+1. The adaptive premise excludes divisors congruent to 4 modulo 5 from p+1, p+5 and p²+5. The exact equivalent statement is that every divisor of (p+1)/2, (p+5)/6, and (p²+5)/6 is 1 modulo 5. Moreover every divisor of the last cofactor is 1 modulo **20**.

Indeed, for n≡1 mod 5 any divisor d of n cannot be 4 if 2n avoids such divisors. If d≡2, then 2d is prohibited. If d≡3, its complementary divisor e=n/d is 2 modulo 5, and 2e is prohibited. A divisor 0 modulo 5 is impossible. Conversely if the divisors of n are all 1 modulo 5, divisors of 2n have only classes 1 and 2. For 6n the same forward argument applies to its divisor 2n, and the reverse allows the classes 1, 2, and 3. The three cofactors equal 30k+1, 10k+1, and 600k²+20k+1.

If a prime q divides the quadratic cofactor, then q≡1 mod 5 and p²≡−5 mod q. As q is already a square modulo 5, quadratic reciprocity shows 5 is a nonzero square modulo q. Thus −1 is a square modulo q and q≡1 mod 4. Combined with q≡1 mod 5 this forces q≡1 mod 20, a property inherited by products of prime factors.

The executable checks all 10001 integers p=60k+1 through 600001. It independently factors all three original numbers and the three cofactors, computes each complete divisor residue set from the factorization, and checks the equivalence on both true and false cases. There are 143 true cases, involving 173 distinct primes in the quadratic cofactors; all their divisors passed the mod-20 conclusion. Testing only whether an original prime divisor is 4 mod 5 would accept another 3918 inputs incorrectly.

This pointwise restriction is independent of primality of p, the 25 masks, and the nested s,d condition. The registered problem’s conclusion still requires a witness among the remaining cases. The Lean module reuses the prime-times-integer divisor classification in MovingOffsets.lean, and Mathlib's quadratic reciprocity in ZMod.
