# A lower bound on the largest odd prime in the repeated-53 branch

Suppose that n is unitary perfect and that 53 is its unique repeated odd prime. Write e = v₅₃(n), a = v₂(n), and let P be the largest odd prime divisor. The two residual cases of the proposed Erdős 1052 reduction H4.R3.H2 both give e ≥ 262144. **In either case P > 53³²⁶ > 2¹⁸⁶⁷.** This is a necessary condition on an actual prime factor of n. The extension in [SUPPLIER-REACHABILITY.md](SUPPLIER-REACHABILITY.md) strengthens the conclusion to P ≥ 2²⁰⁴⁰. [CORE-SUPPLIER-BOUND.md](CORE-SUPPLIER-BOUND.md) gives P > 2²⁰⁴⁸ for the entire stated 4,096-divisible region when a ≡ 2 (mod 4). The uniform upper bound on a remains open.

## A finite inequality

Let S denote the odd prime divisors other than 53. Every member p occurs simply, so p+1 is a factor in the unitary product for 2n. Define

    w(p) = v₅₃(p+1),     L(p) = floor(log₅₃(p+1)),     K = floor(log₅₃(P+1)).

Call p terminal if p+1 has no prime factor in S. For every nonterminal p choose one r in S dividing p+1. Two distinct p cannot choose the same r. Their successors occur in different unitary components and their product would supply r² to 2n.

The three integers 2, 53^w(p), and r are pairwise coprime and divide p+1. Hence 53^w(p)(r+1) ≤ 2·53^w(p)r ≤ p+1. Taking integer logarithms gives w(p)+L(r) ≤ L(p). Sum this inequality over the nonterminals. The successor image has exactly as many elements as there are nonterminals. The omitted vertices therefore number exactly as many as the terminals, and each has potential at most K. Cancelling the potentials on the image gives

    Σ_{p∈S} w(p) ≤ Σ_{p terminal} [K − L(p) + w(p)].

If p is terminal, every odd divisor prime of p+1 other than 53 would divide n and belong to S. Thus p+1 = 2^u 53^v for u ≥ 1, v ≥ 0, and v = w(p). Unique factorization makes (u,v) unique. The term in brackets is K − floor(log₅₃(2^u)). It is nonnegative.

## The contribution from 2

The 2-adic valuation of the unitary-perfect identity gives a = Σ_{p∈S} v₂(p+1). The 53-component contributes one copy of 2, which accounts for the factor 2 in 2n. Every p+1 is distinct and belongs to [1,P+1], so a ≤ v₂((P+1)!) ≤ P. The last inequality follows by summing floor((P+1)/2^j) for positive j.

For the actual repeated-53 hypothesis the binary contribution is zero. The previously registered H4.R1 reduction already gives the witness (13,1613). If 53 divided 2^a+1, then a ≡ 26 modulo 52, so 2²⁶+1 divides 2^a+1. Both 5 and 1613 divide 2²⁶+1. They would therefore be distinct simple prime divisors of n. Each of their unitary components, 6 and 1614, is divisible by 3. This would force 9 to divide n, contrary to the unique repeated odd prime being 53. Thus e equals the entire ordinary sum. [Canonical H4.R1 witness and sieve](https://github.com/lefttosolve2/open-math-agents/blob/bbe66950053a9441603219b76fb106015774eed5/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.lean)

The multiplicative order of 2 modulo 53 is 52. The factor 2^a+1 therefore supplies 53 only when a = 26t with t odd. Since 2²⁶+1 = 53·1266205 and 53 does not divide 1266205, lifting the exponent gives v₅₃(2^a+1) = 1+v₅₃(a) in this case. Otherwise its contribution is zero. The 53-component itself has 53-adic valuation zero. Thus, when P+1 ≤ M and K = floor(log₅₃ M), the total e is at most 1+K plus the terminal sum computed using K and the possible terminals below M.

## The binary exponent from the same terminal primes

Write u(p) = v₂(p+1) and L₂(p) = floor(log₂(p−1)). For a chosen child r, coprimality gives 2^u(p) r ≤ p+1. Since u(p) ≥ 1, subtracting 2^u(p) gives 2^u(p)(r−1) ≤ p−1. Thus u(p)+L₂(r) ≤ L₂(p). Apply the same finite cancellation to these new weights. If P+1 ≤ M and B = floor(log₂(M−2)), it gives

    a ≤ Σ_{t terminal} [B − L₂(t) + u(t)] ≤ (B+1) · #terminals.

The last inequality uses 2^u(t) ≤ t+1 ≤ 2(t−1) for t ≥ 3. Below M = 2²⁰⁴⁸ the sieve retains 1,283 possible terminals. Even the weaker estimate a ≤ 2049·1283 = 2628867 is less than 26·53³ = 3870802. If the binary component supplies four copies of 53, its order condition forces 26 ∣ a and lifting the exponent forces 53³ ∣ a. These divisors are coprime. Consequently the binary component supplies at most three copies throughout the envelope.

Take M = 53³²⁶−1. Among the checked 2,048-bit pairs, exactly 1,168 satisfy 2^u·53^v ≤ M. Here K = 325. Summing their ordinary capacities gives 262083, and summing their binary capacities gives a ≤ 1749547. The two terminal counts alone give e ≤ 262083+3 = 262086. Applying the canonical binary obstruction gives e ≤ 262083, also below 262144. If the largest prime P were at most 53³²⁶, it would be strictly smaller than that odd composite and, as an odd integer, would satisfy P+1 ≤ 53³²⁶−1. This contradiction proves the stated strict lower bound.

## Checking the finite bound

For M = 2¹⁵³⁶, enumerate each u ≥ 1 and v ≥ 0 with 2^u 53^v ≤ M. A candidate p = 2^u 53^v−1 can be omitted if it is at most 2, is 53, has a verified proper trial divisor, or fails Fermat's base-2 congruence. For v > 0, gcd(u,v) > 1 supplies a proper algebraic divisor. For v = 0, primality of a Mersenne number requires u prime. Keep every candidate that survives. Every genuine terminal is included even if a composite also survives.

| B with M = 2ᴮ | K | Candidates retained | Upper bound from ordinary successors | Upper bound on e |
|---:|---:|---:|---:|---:|
| 512 | 89 | 308 | 19,367 | 19,457 |
| 1,024 | 178 | 628 | 76,244 | 76,423 |
| 1,536 | 268 | 948 | 176,554 | 176,823 |
| 2,048 | 357 | 1,283 | 315,203 | 315,561 |

At B = 1536, the bound 176823 is strictly smaller than 262144. At B = 2048 the same argument already excludes the separate residual case 2²⁴ ∣ e, since e is positive and at least 16777216. The final row does not rule out the level-18 case by itself.

A shorter hand calculation gives P ≥ 2²⁵⁶. If P < 2²⁵⁶, then u ≤ 256, v ≤ 44, and K ≤ 44. Apart from the single prime 3, u+v is odd, since 2 and 53 are both −1 modulo 3. For each of 45 choices of v there are at most 128 choices for u. Thus e ≤ (45·128+1)·44+45 = 253529, again below 262144.

The C++ code uses GMP for the Fermat test. The independent Python replay uses built-in integer powers and solves the trial-divisor congruences by multiplicative order. Given a JSON row from the C++ program, it verifies every field. Use `g++ -O3 terminal_sieve.cpp -lgmpxx -lgmp -o terminal_sieve`, then `./terminal_sieve 1536 1000 > row.json` and `python3 replay_terminal_sieve.py row.json`. To reproduce the stronger endpoint, generate the complete ordered list with `./terminal_sieve 2048 1000 --pairs > pairs.txt` and run `python3 check_terminal_bounds.py pairs.txt`. The checked list is `terminal-2048-pairs.txt`. The `--replay` option independently recomputes all 55,245 Fermat tests. `python3 replay_terminal_openssl.py pairs.txt` checks the same list using a primorial gcd and OpenSSL integer exponentiation. Neither requires primality of any retained candidate.

The Lean sources state the finite cancellations, the exact valuation identity, the vanishing binary contribution, and the conclusion that a prime at least 2²⁰⁶ divides n in both residual cases. The full numerical threshold above comes from the mathematical argument and the explicit finite computation. Pinned compiler receipts are tracked separately.

Graham's analysis of squarefree odd parts uses chains of simple prime divisors and Mersenne endpoints. Here the exceptional prime 53 permits endpoints of the more general form 2^u 53^v−1. Maciejewski treats bounded source kernels in the odd dependency graph. The calculation above bounds the total incoming multiplicity of a specified repeated prime under a bound on the largest ordinary prime. [Graham (1989)](https://www.fq.math.ca/Scanned/27-4/graham.pdf) · [Maciejewski (2026)](https://arxiv.org/abs/2605.20475)
