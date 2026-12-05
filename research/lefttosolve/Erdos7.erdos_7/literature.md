# Scope of the mixed-modulus count

The digit-box argument gives a checkable necessary condition for the root. A comparison with the literature puts that count in context.

Let a hypothetical odd distinct cover contain an irredundant subcover, obtained by deleting redundant classes. Write the subcover period as D = ∏ p^e(p). Simpson's theorem bounds the number of classes in this subcover below by 1 + ∑ e(p)(p−1). At most ∑ e(p) classes can have a pure prime-power modulus: each of the e(p) powers for a given prime can occur once. Consequently the original cover has at least 1 + ∑ e(p)(p−2) mixed moduli, with the sum evaluated for the irredundant subcover.

[Simpson, *Covering the integers with arithmetic progressions*, Bulletin of the Australian Mathematical Society (1985)](https://doi.org/10.1017/S0004972700002550)

Schroeder's September 2026 preprint reports that the lcm of any such cover has at least nine prime divisors. Applying that result to the irredundant subcover and using the first nine odd primes gives 1 + (127−18) = 110 mixed moduli. The November preprint of Dai, Li, Li and Yi gives 45 | D, which increases this estimate to at least 111 when the prime 3 has a second occurrence. This is a deduction from external results. The worker's Lean checker has not certified those preprint results.

[Schroeder, rank-nine preprint and proof materials](https://michaelschroeder.ai/research/NinePrimeSupport/companion) · [Dai, Li, Li and Yi, arXiv:2611.15110](https://arxiv.org/abs/2611.15110)

The 51-class argument has a separate elementary derivation and exact verifier. Neither bound addresses a cover with unrestricted support and arbitrarily many mixed moduli. Even the distinct moduli 3q for primes q > 3 have a divergent sum of the digit-box weights 1/(2(q−1)). A proof for all covers must control intersections or restrict possible supports.
