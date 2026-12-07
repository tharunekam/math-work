# The offset dyadic proof of a fourth-power Jacobsthal bound

The candidate gives `Y(x) ≤ 2^20 C x^4` for natural x > 2^2097152, where C = (2^326)^(2(2^326+1)). Combining it with the sixth-power initial estimate gives `Y(x) ≤ (2^20 C + 2^4259858)x^4` for every integer x ≥ 2. The original kernel verdict is pending.

Write T = ⌊log₂ x⌋+1, m = ⌊log₂ T⌋−7, d = 2^m, and c = 1+⌊19T/(15d)⌋. Then 128d ≤ T < 256d, 162 ≤ c ≤ 326, and the terminal exponent E = cd satisfies 19T ≤ 15E and 7E ≤ 9T. Consequently B = 2^E satisfies x^19 ≤ B^15 and B^7 ≤ (2x)^9. The exponent c stays bounded independently of x.

Separate the prime 2 at the start. The successive top blocks comprise primes p ≤ x with 2^(c·2^(m−j−1)) < p ≤ 2^(c·2^(m−j)), for j < m. The final block contains the odd primes p ≤ min(x,2^c). Both disjointness and coverage use these exact boundary conventions.

The Abel estimate using θ(t) ≤ 1.1112t above 2^128 gives outer reciprocal mass ≤ 51/100. The next three blocks have rank two, followed by six blocks of rank four. Each of their reciprocal masses is ≤ 193/250. For j ≥ 10, all shifted exponents are ≥ 162, and every remaining top-block mass is ≤ 4/5. Its even sieve polynomial is ≥ 1/5 and the factorial moment bounds its relative loss by 10(2/5)^n, where n ≥ j+3. Summing over all such j gives at most (50/3)(2/5)^13 < 1/5000. The full bottom block has zero truncation error. The exact weighted total lies below 511/512.

The existing three-rank-two exponent identity gives a power of B equal to 871/384 in the top modulus. Including the fixed bottom factor C and clearing the upper endpoint condition yields D^2688 ≤ C^2688·2^10527 x^10527. The earlier explicit prime-density bound x q(x)^16 ≥ 1 permits an exponent 63·168 = 10584. This strict numerical margin makes the signed survivor count positive at the candidate length. The proof uses the canonical definition of Y, and this polynomial bound leaves the registered near-linear conjecture open.
