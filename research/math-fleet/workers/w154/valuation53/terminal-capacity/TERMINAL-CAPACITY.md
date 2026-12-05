# A lower bound on the largest odd prime in the repeated-53 branch

Suppose that n is unitary perfect and that 53 is its unique repeated odd prime. Write e = v₅₃(n), a = v₂(n), and let P be the largest odd prime divisor. The two residual cases of the proposed Erdős 1052 reduction H4.R3.H2 both give e ≥ 262144. **In either case P ≥ 2¹⁵³⁶.** This is a necessary condition on an actual prime factor of n. The uniform upper bound on a remains open.

## A finite inequality

Let S denote the odd prime divisors other than 53. Every member p occurs simply, so p+1 is a factor in the unitary product for 2n. Define

    w(p) = v₅₃(p+1),     L(p) = floor(log₅₃(p+1)),     K = floor(log₅₃(P+1)).

Call p terminal if p+1 has no prime factor in S. For every nonterminal p choose one r in S dividing p+1. Two distinct p cannot choose the same r. Their successors occur in different unitary components and their product would supply r² to 2n.

The three integers 2, 53^w(p), and r are pairwise coprime and divide p+1. Hence 53^w(p)(r+1) ≤ 2·53^w(p)r ≤ p+1. Taking integer logarithms gives w(p)+L(r) ≤ L(p). Sum this inequality over the nonterminals. The successor image has exactly as many elements as there are nonterminals. The omitted vertices therefore number exactly as many as the terminals, and each has potential at most K. Cancelling the potentials on the image gives

    Σ_{p∈S} w(p) ≤ Σ_{p terminal} [K − L(p) + w(p)].

If p is terminal, every odd divisor prime of p+1 other than 53 would divide n and belong to S. Thus p+1 = 2^u 53^v for u ≥ 1, v ≥ 0, and v = w(p). Unique factorization makes (u,v) unique. The term in brackets is K − floor(log₅₃(2^u)). It is nonnegative.

## The contribution from 2

The 2-adic valuation of the unitary-perfect identity gives a = Σ_{p∈S} v₂(p+1). The 53-component contributes one copy of 2, which accounts for the factor 2 in 2n. Every p+1 is distinct and belongs to [1,P+1], so a ≤ v₂((P+1)!) ≤ P. The last inequality follows by summing floor((P+1)/2^j) for positive j.

The multiplicative order of 2 modulo 53 is 52. The factor 2^a+1 therefore supplies 53 only when a = 26t with t odd. Since 2²⁶+1 = 53·1266205 and 53 does not divide 1266205, lifting the exponent gives v₅₃(2^a+1) = 1+v₅₃(a) in this case. Otherwise its contribution is zero. The 53-component itself has 53-adic valuation zero. Thus, when P+1 ≤ M and K = floor(log₅₃ M), the total e is at most 1+K plus the terminal sum computed using K and the possible terminals below M.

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

The C++ code uses GMP for the Fermat test. The independent Python replay uses built-in integer powers and solves the trial-divisor congruences by multiplicative order. Given a JSON row from the C++ program, it verifies every field. Use `g++ -O3 terminal_sieve.cpp -lgmpxx -lgmp -o terminal_sieve`, then `./terminal_sieve 1536 1000 > row.json` and `python3 replay_terminal_sieve.py row.json`. The accompanying Lean sources state the finite telescoping inequality, its logarithmic edge bound, and its application to the unitary terminal primes. Compiler receipts for those sources are tracked separately from the finite computations.

Graham's analysis of squarefree odd parts uses chains of simple prime divisors and Mersenne endpoints. Here the exceptional prime 53 permits endpoints of the more general form 2^u 53^v−1. Maciejewski treats bounded source kernels in the odd dependency graph. The calculation above bounds the total incoming multiplicity of a specified repeated prime under a bound on the largest ordinary prime. [Graham (1989)](https://www.fq.math.ca/Scanned/27-4/graham.pdf) · [Maciejewski (2026)](https://arxiv.org/abs/2605.20475)
