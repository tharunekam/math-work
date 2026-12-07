# Finite arithmetic verification for the thirteen small excesses

The independent evaluator `unitary-profile.mjs` tests the no-5 branch for an odd primitive abundant number n below 10²¹, with ten distinct prime factors and at least three factors of 3. Its input is one or more excesses E=σ(n)−2n. Run `node unitary-profile.mjs 34` for a short example, or omit the argument to test all thirteen. The script uses integer arithmetic for products, divisor sums, modular operations, bounds, and terminal signs. It rejects an unexplained integer-prime solution and a fallback bound exceeding its sieve. This is an executable arithmetic verification. The separate Lean lemmas cover components of its reasoning.

## Small prime support

Deleting a set of proper divisors with sum E from all proper divisors gives a representation of n, since the sum of all proper divisors is n+E. The verifier first enumerates the support primes from 7 through E and tests small divisors actually guaranteed by that support. Divisors above E cannot appear in a positive representation of E.

For p^a exactly dividing n, σ(p^a) divides σ(n). Every common divisor of n and σ(n) divides E. In particular, if 3∤E, every support prime p≡2 modulo 3 has even exponent: for odd a, p+1 divides σ(p^a). More generally, if the exponent of 3 in E is smaller than its exponent in n, it is the exact exponent of 3 in σ(n)=2n+E. For p≡1 modulo 3 the contribution of p^a to this valuation is v₃(a+1). For p≡2 and a odd it is v₃(p+1)+v₃((a+1)/2), and for even a it is zero. Only the indicated lower bounds on these valuations are used to discard exponent prefixes. They also follow without a valuation theorem: if u≡1 modulo 3 and 3 divides the number of terms, split the geometric sum into three blocks. Each factor 1+u^t+u^(2t) is divisible by 3. Repeating the factorization extracts one factor of 3 for each power of 3 dividing the length. For p≡2 and a odd, first factor out p+1 and apply the same argument to the series with base p² and length (a+1)/2.

The nine prime slots after 3 are partitioned by their residue modulo 3. Within each class, the i-th available prime above E is a lower bound on the actual i-th prime. Keep the actual exponent assigned to that rank. Lowering prime bases then decreases n and increases σ(n)/n, since σ(p^a)/p^a=1+1/p+⋯+1/p^a. Replacing unassigned factors by p/(p−1) gives a further upper bound. These two inequalities bound the exponent enumeration, with the known lower bound 3³ and the required even exponents. They compare natural-number products after clearing denominators.

Each surviving exponent vector undergoes independent residue tests. Modulo 3^min(v₃(n),5), only σ(n) is needed, since 2n vanishes. Modulo 64 both n and σ(n) are retained. For a known prime the state uses its actual power and its actual geometric series. For every unknown prime the test allows all residues in its prescribed class modulo 3, or all odd residues modulo 64. Enlarging these domains preserves every actual candidate.

## Unitary prefixes and bounded prime domains

At a branch let X be the product of all known exact prime powers, S=σ(X), and let the remaining primes be greater than E. Because X is a proper divisor, S<2X. For a possible next p^a, gcd(Xp,Sσ(p^a)) must divide E. In particular p∤S. Among the externally ordered slots, the first eligible prime above the previous lower bound is a valid new minimum even if the earlier minimum is not attained. A future assigned prime must exceed that minimum. If a scan runs out of precomputed primes, the verifier retains the first integer beyond the sieve in the allowed class as a conservative lower bound.

An exact completion satisfies S | 2Xr+E, where r is the product of unassigned prime powers. Put d=gcd(2X,S), M=S/d. Necessarily d|E and
$$
r\equiv -(E/d)(2X/d)^{-1}\pmod M.
$$
Every unknown prime is a unit modulo M. Thus the target residue must be a unit as well. For each slot the verifier enumerates a necessary domain using the size bound, the abundance bound, the order constraints, and the known common-divisor test. Enlarging later slots of the same residue class to at least a candidate value gives a monotone upper limit on that candidate. The independent domains need not satisfy pairwise ordering, so the sets of possible products are supersets. It is sound to reject only when their products cannot reach the target. The verifier multiplies the residue sets in two groups and tests for a match by inversion. Its resource caps return “possibly compatible” and disable this pruning rule.

When the residue test leaves a branch open, the verifier explores every prime in one completely bounded domain. If every domain is broad, let p be the smallest unassigned prime. If the sum of the unassigned exponents is t, then Xp^t≤n<10²¹. A globally smallest prime must be the first unassigned slot of its own residue class. The program tries both possible classes up to this bound and checks the sieve is long enough.

## The last prime power

If only p^a remains, put F(p)=2Xp^a+E−S(1+p+⋯+p^a). The cofactor has S>E and is deficient. After division by p^a, the function is

$$
2X-S-S\sum_{j=1}^{a-1}p^{-j}-(S-E)p^{-a}.
$$

It is strictly increasing for positive p. There is at most one integer root. At exponent one the equation is $(2X-S)p=S-E$, so the program checks exact divisibility and the indicated integer quotient. At higher exponents it searches signs by bisection on the size-bounded interval. It checks the possible root by exact arithmetic, ordering, the residue class, and trial division. A mathematical bisection certificate needs only strict signs on adjacent integers, or one exact root plus its incompatibility. `Terminal.lean` formulates the integral cross-product inequality, sign propagation, uniqueness, adjacent-sign exclusion, and the bridge to σ(Xp^a).

A zero-candidate run covers the complement of the small-divisor subset-sum branches. It proves the stipulated candidates are pseudoperfect by exclusion of all remaining support and exponent possibilities.
