# A separate lower bound at the high 53-adic levels

If n is unitary perfect, 53 is its only repeated odd prime, and **v₅₃(n) ≥ 16,777,216**, then its largest odd prime divisor P satisfies **P > 2³³⁵⁷**. In particular this holds throughout the higher residual branch of H4.R3.H2. There is no congruence restriction on v₂(n) in this argument.

Assume P ≤ 2ᴮ, so P+1 ≤ 2ᴮ by parity. Write K = floor(log₅₃(2ᴮ)). As proved in [TERMINAL-CAPACITY.md](TERMINAL-CAPACITY.md), the binary seed cannot supply 53 and the ordinary 53-adic supply is bounded by a sum over terminal primes t = 2ᵘ53ᵛ−1. Each terminal contributes at most K − floor(log₅₃(2ᵘ)). All these terms are nonnegative.

For 2ᵘ53ᵛ ≤ 2²⁰⁴⁸, retain all 1,283 candidates from the archived 2,048-bit list, which includes every possible prime in that range. For larger values up to 2ᴮ, use an elementary divisor sieve. If v is positive and gcd(u,v)>1, the candidate factors algebraically. If v = 0, primality requires u to be prime. For every other candidate, remove it if a prime q ≤ 1,000,000 satisfies 2ᵘ53ᵛ ≡ 1 (mod q). Here t > 2²⁰⁴⁸−1, so any such q is a proper divisor. Include every survivor, whether prime or composite.

| B | Pairs retained | Upper bound on v₅₃(n) |
|---:|---:|---:|
| 3357 | 48,046 | **16,762,565** |
| 3358 | 48,092 | 16,777,299 |

At B = 3357 the ceiling falls below 16,777,216 by 14,651. At B = 3358 this specific estimate exceeds the threshold by 83. The largest P is odd, so the excluded closed range establishes the strict bound.

The first verifier computes powers using GMP. It groups exponents u by 2⁻ᵘ (mod q) and looks up 53ᵛ. The other groups v by 53ᵛ and looks up 2⁻ᵘ. It computes every binary size using independent 32-bit integer digits and sums the final capacities by dyadic exponent. Both are compiled with warnings treated as errors.

```sh
g++ -O3 -Wall -Werror hybrid_terminal_sieve.cpp -lgmpxx -lgmp -o hybrid
./hybrid terminal-2048-pairs.txt 3358 1000000
g++ -std=c++20 -O3 -Wall -Werror replay_hybrid_terminal_sieve.cpp -o replay
./replay terminal-2048-pairs.txt 3357 1000000
./replay terminal-2048-pairs.txt 3358 1000000
```
