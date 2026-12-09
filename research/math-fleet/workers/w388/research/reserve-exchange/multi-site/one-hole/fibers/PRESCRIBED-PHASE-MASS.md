# Least CRT phase mass of a prescribed admissible pattern

Let I be any interval of H consecutive integers and give each prime p≤z an independent uniform deleted residue. This is exactly uniform translation modulo the full primorial, by CRT. Write μ_z(D) for the probability that the surviving sites of I are exactly D. A set D is prime-admissible if it omits a class at every prime. For fixed A>1, all sufficiently large H satisfy

    exp(−C_A H/log H) ≤ min_{D admissible in I} μ_{H^A}(D) ≤ exp(−c H/log H).

For a sufficiently large absolute constant C, every such set also satisfies μ_{CH}(D) ≥ exp(−O(H log log H/log H)). The estimates are uniform in the site locations and the number of protected sites. The second display is a lower bound at a different cutoff.

## Deterministic stock and initial protection

For any arrangement of the forbidden rows through H, the full stock has T≪H/log H, uniformly. One standard form of the Selberg upper sieve (or the arithmetic large sieve) gives T≪(H+u²)/(sum_{d≤u} μ²(d)/φ(d)) for u=floor(sqrt H), since one class is missing at every prime through u. The denominator is ≫log u by summing μ²(d)/d. This also bounds s=|D|, since one can choose missing classes through H and then D is contained in the stock.

Write ν_p(D) for the number of occupied classes. The event that D survives through H has probability product_{p≤H}(1−ν_p(D)/p). For p≤2s a missing class costs at most log p in negative log probability. The sum is O(s) by Chebyshev. For p>2s the individual cost is at most 2s/p. If s≤sqrt H the resulting O(s log log H) is ≪H/log H. Otherwise the prime reciprocal sum beyond 2s is O(1). The empty set costs nothing. Thus the total initial survival probability is at least exp(−O(H/log H)).

## Disjoint later hits

Condition on any complete old phase in that event. Its stock consists of s prescribed and B=T−s surplus sites. Each q>H distinguishes all T sites. Among the later primes Q, require that each surplus site is hit exactly once, by its own prime, while every other prime misses the entire stock. Distinct site-to-prime injections give disjoint events. Their total probability is

    product_{q∈Q}(1−T/q) · B! · e_B((1/(q−T))_{q∈Q}).

Here e_B is the degree-B elementary symmetric function, with e_0=1. If h=sum_{q∈Q}1/q and h>B/H then the ordered sum in this expression is at least (h−B/H)^B. After any partial injection at most B terms of size at most 1/H have been removed, and 1/(q−T)≥1/q. For large H the prefactor is ≥exp(−2Th).

For Q=(H,H^A]∩primes, Mertens gives h=log A+o(1), uniformly positive for fixed A. Together with B,T≪H/log H the one-hit event has probability at least exp(−O_A(H/log H)) for every permitted old stock. For Q=(H,CH]∩primes the prime number theorem gives h=(log C+o(1))/log H. Choose log C larger than twice the absolute stock bound T log H/H. Then h−B/H≫1/log H, giving the stated linear-cutoff bound. Translating the interval changes none of the constants.

For sharpness take the translates p−H with H<p≤2H prime in {1,…,H}. The entire family is admissible since every prime ≤H misses the translate of zero, and every prime >H exceeds its cardinality. The 2^{π(2H)−π(H)} subsets are pairwise different exact outcomes. Their probabilities sum to at most one. Translating yields the same conclusion on I.

## Literature and finite verification

The entropy scale H/log H for counting possible patterns and exact inclusion-exclusion formulas in a related all-integer-modulus model are treated by Mario Raso and Daniele Venturi, arXiv:2609.08528. The result here concerns the smallest positive probability in the uniform **prime-only CRT phase law**, for specified cutoffs. The analytic inputs are the classical upper-bound sieve, Chebyshev bounds, Mertens' prime reciprocal estimate and the prime number theorem. This deduction and finite arithmetic checks are research evidence. No Lean formalization is claimed here.

`check-prescribed-phase-mass.cjs` computes the entire exact CRT distribution for H=2,…,14 and z=H² by accumulating integer residue-class multiplicities. Separately, it computes the total single-hit lower bound for every old-stock/subset pair by a coefficient recurrence. It verifies the lower bound, exact positive support, and conservation of the primorial period for every tested case. Run `node check-prescribed-phase-mass.cjs` for the stored JSON. Independent mathematical review by W383 checked the conditioning, cost of the small primes and required ordering of constants at the linear cutoff.

References: [Raso and Venturi](https://arxiv.org/abs/2609.08528); H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53 (2004), chapter 7 (large sieve).
