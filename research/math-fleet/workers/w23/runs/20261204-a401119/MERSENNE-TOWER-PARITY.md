# Reciprocal parity above odd Mersenne-prime indices

Ordinary proof and complete Lean candidate, not yet kernel-verified (211 declarations). Let m≥3 be odd and p=2^m−1 prime. For every k≥0 the conjectured count in degree 2^k(2m) is odd; more strongly, the ordinary inverse is the unique fixed admissible Frobenius orbit under inversion. For example, this covers all towers above degrees 6, 10, 14, 26 and 34. It does not classify the remaining pairs or prove the conjecture's exact count.

A fixed orbit at degree 2m gives d² ≡ 2^i mod 2^(2m)−1. Choose j with 2j ≡ i mod m, possible since m is odd. Reducing to p produces d ≡ ±2^j mod p, since this is an equation over a prime field. The positive root acts linearly on the entire subfield GF(2^m), giving differential uniformity at least 2^m>4. The negative root restricts to the inverse Frobenius orbit. Normalize the exponent there and apply the already kernel-verified direction matching theorem to the quadratic extension: the unit-circle exponent has sign ±1 and the full orbit must be that of the ordinary inverse. The verified doubling implication propagates the statement to every higher quadratic extension. Nonfixed orbits occur in disjoint reciprocal pairs, proving oddness. No assumption about infinitely many Mersenne primes is needed. The ordinary argument is independent of any finite degree-10 classification.

# Verification scope

A separate cumulative index now records 803 distinct fully guarded declaration names through the first degree-10 census attempt. The two modules with genuine guards in that attempt are included; the parser diagnostics in TenPacked confer no guard credit. The two-token repair is preserved as packet 100.
