# A lower bound on the product of arbitrary screening primes

For every integer N≥9,970,368 and every finite set Q of primes with

    ∏_{q∈Q, q>7} q ≤ 2^68,

there exist s≥2, t≥1 such that u=N−F_s−C_t is an odd integer ≥3 coprime to 2·3·5·7 and to every q in Q. In fact, radical at most 2^64 leaves at least two **distinct residual values** u. Radical at most 2^60 leaves at least three. The theorem allows every prime value and arbitrary reuse of the same prime in many Fibonacci and Catalan rows. It proves no primality assertion for u.

Equivalently, if someone covers **every** eligible shift for this N by choosing prime divisors of its residuals, the product of the distinct chosen primes exceeding 7 has base-2 logarithm at least 70,535/1,024 = 68.8818359375. All asserted bounds already follow using finitely many fixed shifts ≤9,970,365. In particular, whenever 9,970,368≤N≤2^68 an ordinary covering modulus of size ≤N is too small. A counterexample could still have composite residuals with product of distinct verifying primes exceeding N. This result applies to selected divisors of a counterexample even if their product is huge; it only gives a lower bound on that product.

## Proof

Write r=N mod 210. For each of the 210 values of r the archive gives nonnegative integer weights w_z supported on some eligible distinct sums z=F_s+C_t satisfying gcd(r−z,210)=1. Put D=1024 and L(q)=floor(D log₂ q); computationally L(q) is the bit length of q^1024 minus one. For each prime q>7 define

    e_q = max(0, max_b ∑_{z≡b (mod q)} w_z − L(q)).

For any prime set Q, even allowing any independently chosen residue b_q at each q, the total weight covered by its classes is at most ∑_{q∈Q,q>7}(L(q)+e_q). For the actual N, choose b_q=N mod q. Primes 2,3,5,7 miss all these shifts by construction. Set W_r=∑_z w_z−∑_{q>7}e_q. The weight left uncovered by Q is at least W_r−D log₂(∏_{q∈Q,q>7}q). This is a union bound over prime classes. If its value is positive, some eligible shift survives. In general divide it by the largest single weight in that case and round upward to obtain a lower bound on the number of distinct surviving shifts. Prime powers repeat the same divisibility class and do not reduce the required radical.

Every w_z is at most L(31). To compute all nonzero e_q, inspect **every prime ≤31** other than the four free primes, and every prime factor of every positive difference of two distinct supported shifts. A prime outside that finite inventory exceeds 31 and all of its classes are singletons or empty. Its maximum weight is at most L(31)≤L(q), hence e_q=0. This includes the case of small singleton buckets, which are explicitly checked whenever q≤31.

`verify_shared_cost.py` reconstructs original sums with fast doubling and integer binomial coefficients; it verifies positivity, parity, the four free-prime residues and the weight cap. It factors positive differences ≤10^7 by exact trial division, caches the factors, reconstructs each individual e_q from the weights alone, and uses exact integer logarithm floors. It checks all 210 residue cases. The minimum W_r is 70,535, attained only at r=105. The largest supported shift across all tables is 9,970,365, and the largest integer weight is 4,598. `verified.json` includes all 210 results and the exact minimum number of surviving shifts at 13 product budgets.

## Reproduction and scope

Run `python verify_shared_cost.py --output current.json` and `cmp current.json verified.json`. The verifier uses only the Python standard library and the supplied `weights.json.gz`. The entire proof is unaffected by floating-point optimization or any third-party solver. To regenerate candidate weights from scratch, use `bash generate.sh`. Discovery used NumPy and scipy.optimize.linprog and rounded weights down to integers. Re-verification recomputes all slack exactly, even if a rounding or solver approximation created an additional positive e_q. If a solver version yields different weights, the archived integer weights remain directly verifiable.

This product bound complements the W39 finite-prime roughness result in the separate smaller-height search. That result fixes a consecutive set of primes. Here the prime sizes, utilization across rows, and cardinality can vary, with their total radical as the constraint. The original question and prize appear in [Sun, Conjecture 1.13 and Remark 1.14](https://arxiv.org/pdf/0901.3075#page=5).
