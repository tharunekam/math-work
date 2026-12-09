# Weighted unit-fiber collision majorant: odd 14 / even 20

This extends generation 34's charged multiplier refund and selective-period inventory. It is a fixed-progression admissibility theorem, **not** the full OEIS A154404 conjecture.

For an even modulus M and target residue R, let S be the set of odd prime divisors p of M with R nonzero modulo p. If |S| <= 14 for odd R or <= 20 for even R, the progression contains infinitely many represented integers (odd prime + positive Fibonacci + positive Catalan). Arbitrarily many zero-residue prime factors and arbitrary prime powers are allowed.

## Weighted fibers

For each parity and anchor mask choose the finite integer-weight distribution in certificate.json. Its entries (m,a,w) are positive multipliers m and positive weights w, with a a unit modulo d (d=1 allows a=0). Write W for the sum of weights. Take T a common multiple of 6, d, the Fibonacci pair periods of the primes of M, and the finite inventory periods. Choose (m,a) with probability w/W and then a uniform unit u modulo T satisfying u=a modulo d. Use a positive representative u. The parity constraint 3|m iff R is odd ensures R-F_(mu) is odd; the even Catalan chosen later preserves that parity.

For a prime p of pair period P, put Q=P/gcd(P,m) and g=gcd(Q,d). The map U(T) -> U(Q) x U(d) has image the pairs agreeing modulo g: this follows from the ordinary CRT followed by lifting to a unit at all remaining prime powers. All nonempty fibers have equal size by the homomorphism property. Therefore conditional on a, the projection to U(Q) is uniform on x=a mod g, with phi(Q)/phi(g) possibilities. For a fixed m, the probability of a specific x in U(Q), including the multiplier weight, is

  phi(g)/(W phi(Q)) * sum_{a=x mod g} w_(m,a).

Define A_(m,g)=max_{b in U(g)} sum_{a=b mod g} w_(m,a). Since F_(mu) depends only on u mod Q, the earlier parity-period collision lemma (generation 30) gives at most c_m(Q) unit points realizing any fixed nonzero residue, where c_m(Q)=2 if m is odd or 4 divides Q, and 1 otherwise (the prime 5 is handled by exact inventory). Hence each nonzero residue has probability at most

  B(P) = sum_m c_m(Q) phi(g) A_(m,g)/(W phi(Q)).

This aggregates fiber weights before taking the maximum, instead of adding the individual fiber maxima. It permits a nonuniform distribution while retaining a sharp upper bound for the unenumerated primes. For d=1 this specializes to the earlier multiplier majorant. The exact finite prime probabilities are calculated directly on the unit fibers, with the nonzero residue maximum taken after summing all weights.

For P>100000 use phi(Q)^2 >= Q/2 and Q >= P/m. Since phi(g) A_(m,g) <= phi(d) max_a w_(m,a), a valid common tail bound is

  sum_m 2 phi(d) max_a w_(m,a)/(W max(1,floor(sqrt(100000/(2m))))).

The stated phi inequality follows prime-power by prime-power (only the factor 2 can contribute a factor 1/2). The mass inequality follows because every unit class modulo g has exactly phi(d)/phi(g) unit lifts modulo d. The finite period tail includes every even P from 182 to 100000 except proven inventory divisors. Upward integer rounding in both verifiers preserves the upper bound.

## Charge/refund and consequence

Let A_m be the odd prime support of F_m, H the anchor set, D=S intersect H. For every prime in M, p divides F_(mu) iff p divides F_m: the Fibonacci rank of apparition divides P and gcd(u,P)=1. Charge C=sum w|A_m minus D|/W. This counts zero-residue hits and overcharges primes not in M. For a finite nonzero prime p outside H subtract its charge Z_p=Pr(p in A_m) from its maximum nonzero-residue hit probability V_p. For p in D use V_p without subtraction. For unknown nonzero primes use the upper tail B without refund. No per-multiplier support restriction is required, since this argument bounds the expectation of the total number of hits.

A uniform upper bound on that expectation is C + sum_{p in D} V_p + the largest k-|D| elements of the list consisting of V_p-Z_p for inventory p outside H, k copies of B, and k zeros. Zero padding allows fewer than k actual nonzero primes. This is strictly below 3 in every certified leaf. Some positive Fibonacci index therefore hits at most two odd prime coordinates (including zero-residue coordinates). Apply the earlier reviewed two-odd-coordinate even Catalan support theorem to make R-F_s-C_t coprime to M, then Dirichlet's theorem gives infinitely many positive prime residuals in that progression. This relies on those existing lane lemmas, not a new independent proof of them. It does not prove representation for each integer in the progression.

## Arithmetic replay

Twenty additional periods supplement the earlier inventory. The identity that P is a pair period modulo p iff p divides gcd(F_P,F_(P+1)-1) justifies the period exclusions; complete factorizations are verified by multiplication and recursive Lucas primality tests. Exact orders are checked by recurrence in the primary verifier and fast doubling with prime-factor division in the cross verifier. There are 196 odd inventory primes, 278 recursively certified primes including auxiliary factors, 26 multipliers, and 49,869 finite/infinite tail profiles. All 32 odd anchor leaves and 64 even anchor leaves pass. Both independent arithmetic implementations give the same worst upper bounds 178000043/60000000 and 89874637/30000000, respectively.

Replay in this directory using Python with sympy and numpy:
```
python verify.py > verify-result.json
python cross.py > cross-result.json
```
inventory.py regenerates factors.json, used by cross.py. All mathematical inequalities are exact integer or rational; decimal fields are display only. LP was used solely to discover integer weights. No LP answer is trusted by verification. This is not Lean verification or independent analytical review.

The unweighted extended inventory failed odd-14 mask 10 and even-20 masks 60 and 62. Nonuniform unit fibers modulo 24 for the odd leaf and modulo 12 for the two even leaves resolved them. A previous naive fiber maximum and forced-residue conditioning attempt did not give these bounds. The odd-15/even-21 thresholds and universal progression admissibility remain open, as does the original pointwise conjecture. Preserve the authorship and prior mathematical sources in earlier W39 checkpoints.
