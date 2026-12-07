# A lower bound on simultaneous fresh prime divisors

Fix the 260 phases of `stripe-720-density.json`. For each of the 27 actual surviving coarse cells, the JSON gives a finite set of exponent pairs, recorded as normalized offsets `(u,v)` at step 4320. Each listed pair evades every old divisor. Among **any four** listed pairs in a given cell there is no prime coprime to the existing CRT modulus that could cover all four, for any choice of the new multiplier phase.

If a prime did so, all four monomials would have the same nonzero residue modulo it. Their exponent differences span the integer lattice computed by `hermite`. Taking any integer basis of this rank-two lattice, both associated differences of monomials must then vanish modulo the prime. Negative exponents are cleared using powers of 2 and 3, which are units at a fresh prime. Two-dimensional lattice reduction produces a short basis for computing the full integer gcd efficiently. Every prime divisor of every resulting gcd already divides the old CRT modulus.

The pigeonhole principle now applies separately within each cell. Each fresh prime can cover at most three of its listed witnesses, so at least the ceiling of the number of witnesses divided by three fresh primes are needed. The verifier recomputes all integer gcds from scratch and imposes no prime-sieve bound. It does not require the proposed new primes or their phases as inputs.

Run `python3 stripe_720_prime_pigeonhole.py` beside the other period-720 certificates. The present data use ten witnesses per cell, give 5,670 four-point sets and 707 distinct lattices, and force at least four distinct fresh primes on each of the 27 cells. The earlier seven-witness version used 238 lattices.
