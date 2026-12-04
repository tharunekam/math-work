# A surviving Catalan row for the 355-prime Hou–Zeng wheel

At Fibonacci index s = 948643375683 and Catalan index t = 107440632, both terms are even. For the specified odd progression n, the 355-prime wheel leaves n − F_s − C_t coprime to twice its odd modulus. The only primes with F_s congruent to the assigned residue are 5, 19 and 211. The Catalan residues modulo those primes are 2, 14 and 36. The certificate verifies all 355 residuals.

Write P for the product of the 355 odd primes and n₀ for the selected odd CRT class. Dirichlet's theorem on arithmetic progressions gives infinitely many primes in the reduced residue class n₀ − F_s − C_t modulo 2P. Adding F_s + C_t gives infinitely many represented integers in this fixed progression. This argument uses one fixed Catalan index. Whether arbitrarily large Catalan indices survive this complete profile remains open here.

## Limitation of the weight bound at an index with three zero targets

Put w(x) = log(2x/(x+1))/log x. The function g(x) = log(2x/(x+1)) − log(x)/(x+1) has g(1) = 0 and derivative log(x)/(x+1)² > 0 for x > 1. Thus w decreases. For distinct odd primes, the largest possible sum of three weights is at 3, 5 and 7. Their exact floors on scale 2000 are 738, 634 and 575, giving the strict upper bound 1950/2000 < 1. For 5, 19 and 211 the corresponding floors are 634, 435 and 257. Their real sum is approximately 0.6640141. The counting exponent supplied by this three-weight argument remains positive.

## Avoiding all 352 nonzero target residues

Fix this same s. Let Q contain the 352 wheel primes for which r_q − F_s is nonzero modulo q. Take the progression

    t ≡ −2  (mod 2 · ∏_{q∈Q} q²).

For each positive t in it, the second least significant base-q digit of t is q−1 and q does not divide t+1. Doubling t causes a carry at this digit. Kummer's theorem and the identity C_t = binom(2t,t)/(t+1) give q dividing C_t for every q in Q. The index t is even and hence C_t is even. On this progression, the complete wheel survival condition is equivalent to C_t being indivisible by 5, 19 and 211. The computation above does not require that its particular t lie on this auxiliary progression. Infinitude on the auxiliary progression is a separate simultaneous-digit problem.

## Exact computation

The first calculation uses a segmented Eratosthenes sieve and Legendre valuations in C_t = (2t)!/(t!²(t+1)). A separate full odd bitset and Kummer carries in C_t = binom(2t+1,t)/(2t+1) give the same residue modulo the odd wheel product and give the 2-adic valuation 16. Matrix exponentiation modulo 2P independently checks the Fibonacci residues obtained by per-prime fast doubling. The verifier computes the final gcd directly.
