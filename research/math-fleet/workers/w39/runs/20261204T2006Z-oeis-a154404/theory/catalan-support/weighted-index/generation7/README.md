# Generation 7: stronger obstruction to finite progression wheels

Written mathematical extension and exact arithmetic certificate, not a Lean proof or a solution of the original conjecture.

**Theorem.** In any fixed progression n = r mod M of prescribed odd target parity, with at most 18 distinct odd prime divisors of M, infinitely many n have a registered representation. For even target parity the corresponding limit is 27. A progression containing only finitely many represented n must therefore have at least 19 (odd targets) or 28 (even targets) distinct odd prime divisors of M. For odd M, apply the even refinement modulo 2M to deduce the bound 28. The positive-proportion growing-multiplicity result of ../POSITIVE-PROPORTION.md applies with the strengthened limits, using the same proof.

This extends the previous limits 17 and 25 in ../README.md. The construction depends on the existing two-odd-coordinate support theorem in ../../TWO-ODD-COORDINATES.md and its cited prior art. It suffices to find a Fibonacci index i of opposite value parity to the target for which at most two odd primes dividing M hit F_i = r modulo p. The two-coordinate support theorem supplies an even Catalan number that is a unit at the hit primes and divisible by all other odd primes dividing M (use the corresponding zero/one-coordinate cases if necessary). Consequently the resulting shift leaves a reduced odd-prime class modulo the parity-refined modulus. Dirichlet gives infinitely many representations. No change to the registered indices is needed: choose i positive and sufficiently large in the periodic class. This is precisely the sufficient condition already used in the parent proof.

## Exact weighted coverage

Use B=2520 and the nonnegative integer weights in the certificate, supported on i = 0 mod 3 for odd targets and on i not = 0 mod 3 for even targets. Fibonacci parity is periodic modulo 3. W is the total weight. Choose residue j modulo B with probability w_j/W and an index uniformly in that class in a common multiple of B and all relevant periods.

For an odd prime p let P be the least Fibonacci pair period; g=gcd(B,P); m_r=sum of w_j for j = r mod g. The probability of index i mod P equals g*m_(i mod g)/(P*W) by CRT. The hit probability at any prescribed residue r modulo p is bounded by the maximum mass of a Fibonacci-value bucket, which can be computed exactly for known p.

For p != 5 the two roots alpha,beta of X^2-X-1 in a quadratic splitting field satisfy beta=-alpha^(-1). The pair period P is the least common order of alpha,beta; P is even by the determinant -1 of the Fibonacci step. Hence alpha^2 has order P/2. For indices of the same parity, equality of Fibonacci values implies either equal alpha-powers or alpha^i alpha^j = -(-1)^i by Binet and elementary factoring. Thus for odd i the only distinct same-parity partner is -i mod P. For even i there is at most the partner P/2-i mod P when 4 divides P; when P=2 mod 4 there is none. Indeed solve the equation in the even-index cyclic subgroup of order P/2. If a partner coincides with the original state after projection, counting its mass twice is safe. Therefore an upper bound for any bucket is U(P)=g/(P W) times the sum of the maximum even-state pair marginal mass and maximum odd-state pair marginal mass. The repeated-root prime 5 is handled exactly by the inventory.

## Cover every prime, not just a search cutoff

Let G_d=gcd(F_d,F_(d+1)-1). For every prime p, p divides G_d iff its Fibonacci pair period divides d, since the transition on pairs is invertible. For P<=360 remove from G_P every power of each prime dividing any G_d for d<P. The remaining integer has precisely the primes of exact period P as its prime support (unless the integer is 1). This uses gcd only. Trial-divide by every prime through L, with L=200000 for odd targets and 100000 for even targets. Exact modular iteration checks each discovered odd prime's period and computes its largest bucket. The residual cofactor n has no prime divisor <=L; its number of distinct prime divisors is bounded by the largest u with (L+1)^u<=n. Include u copies of U(P), even if the actual number of prime divisors is smaller. This avoids any assumption about large cofactor factorization or probable primality.

For all even P>360, bound U(P) by direct enumeration up to the point at which 2B(max_even w+max_odd w)/(PW) cannot exceed the largest U already encountered. This crude bound holds because each parity contributes at most two states and a single state has mass at most B*max w/(PW). Beyond the cutoff the bound decreases. Include K copies of the resulting tail bound. For at most K distinct odd primes, the sum of the K largest entries of this overcounting multiset is an upper bound on the expected number of hit primes. The exact values are

- odd target, K=18: 8550555558899/2859999996854 < 3;
- even target, K=27: 126170437683483559/42493879966004896 < 3.

Thus some admissible index in the finite common period has at most two hits. This proves the claimed strengthened sufficient condition. It is independent of the sizes of the odd prime factors of M. The prior proof of positive-proportion growing multiplicity only needs this index and the existing support theorem; its estimates are unchanged.

## Verification and limits

Run python3 verify_certificate.py certificates.json.zlib.b64 (standard library only; do not use Python -O). The compressed base64 text contains a two-row JSON array of the complete integer weight arrays, parameters and exact expected sums. Decode with base64 and zlib. No optimizer or floating-point assertion is used in verification. Weight selection used a sparse linear program with rounded integer weights; the second implementation used independent fast doubling, trial division, a different gcd stripping method and direct period-tail cutoff. Verification.log records its actual successful outputs (filename verification.log).

The same searches at the next larger even limit K=28 and some smaller inventory choices did not supply a certificate; this is not a proof that the limits are optimal. Neither these arithmetic certificates nor the previously completed concrete ECPP/Lean proof settle universal positivity. No upstream filing.
