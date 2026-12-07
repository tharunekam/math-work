# Mersenne exponents through 16384

For n=2^e−1, the registered period hypothesis holds exactly when 10^(n−1)≡1 modulo n. Exponents divisible by 4 fail because 5 divides n. For all others 10 is a unit, so the condition is equivalent to 10^(2^e)≡100 mod n.

The checker generates primes up to 1,000,000 by Eratosthenes and uses the [divisor congruences](mersenne_sieve.md) to exclude exponents. For every remaining exponent it performs the e repeated squarings of 10 exactly. To reduce a square z modulo 2^e−1, split z at bit e, add the two pieces, and subtract 2^e−1 if needed. The partial sum is less than twice the modulus because the input residue is already reduced.

For each passing modulus with e>2 the checker verifies e is prime by the sieve and evaluates the deterministic Lucas–Lehmer recurrence starting at 4, with e−2 steps; it verifies that the last residue is zero. For e=2 the result is n=3. The primality equivalence is recorded in [GIMPS's description of Lucas–Lehmer testing](https://www.mersenne.org/various/math.php).

Among all 16,383 admissible exponents from 2 through 16,384, the sieve excludes 13,768 and direct evaluation handles 2,615. Exactly 23 Mersenne numbers pass the base-10 test; all are prime. The complete exponent list is in the transcript. This is an exhaustive bound only on the exponent in the registered Mersenne alternative.
