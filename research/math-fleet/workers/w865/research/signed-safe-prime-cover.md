# A finite uniform certificate for every signed base

For every admissible c congruent to 3 or 5 modulo 8, and every integer |c| ≤ n ≤ 10719085165955180062117769285640969763059319812838465701501139644536665854535588151786994771804815361, the least positive discriminating modulus is prime. The extra base-three assertion also holds throughout 2 ≤ n ≤ 10719085165955180062117769285640969763059319812838465701501139644536665854535588151786994771804815361. These are finite portions of OEIS A392775. The assertion about the limit remains open.

Use the composite and nonunit estimates in safe-and-fermat-prime-equivalence.md. At n ≥ 1024, a least modulus m < 6n−6 must be prime. Indeed, odd prime powers have capacity at most (3/2)m^(2/3) ≤ m/6 for m≥1024. For odd moduli with multiple prime factors the bound is m/6+1 unless the same prefix is distinguished by a smaller prime factor. Even moduli either reduce to a smaller odd modulus or have capacity at most m/8. A least modulus always satisfies m≥n, and nonunits were excluded at n≥1024 independently of c.

Suppose 4n−1 ≤ p < 6n−6 and p=2q+1 with p,q prime. If |c|≤n and c is admissible, then c is neither 0 nor ±1 modulo p. The order of c modulo p divides 2q and must be divisible by q. The separated prefix for q has length (q+1)/2=(p+1)/4 by the triangular collision formula, so p separates n terms irrespective of c. The least modulus is thus below 6n−6.

Each certificate row covers every integer from the first uncovered n through (p+1)/4. The verifier checks both interval endpoints. For small entries it uses exact trial division for p and q. For a large entry let 2^e divide q−1 with 2^(2e)>q, and let b^((q−1)/2) be −1 modulo q. For each prime divisor r of q this congruence forces the order of b modulo r to contain the full two-part of q−1. Thus r≥2^e+1>√q and q is prime. The congruence 2^q=−1 modulo p now forces the order of 2 at every prime divisor r of p to equal 2q or 2. The latter case would give r=3. The verifier independently checks that 3 does not divide p. Then r≥2q+1=p, giving primality. The alternative argument uses q|(r−1) for every prime divisor r once r≠3.

All smaller n≥|c| through 1023 were exhausted in the signed-base replay already recorded on this branch. For c=3 and n=2, the two terms 2 and 6 coincide modulo 1, 2, and 4 but differ modulo 3, giving least modulus 3.

Run `node verify-safe-cover.js signed-safe-cover.json` from the certificate directory. The ordinary integer verifier checks the finite witness. It does not produce an official Lean root verdict.
