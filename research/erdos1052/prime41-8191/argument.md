# Forcing 8191 in the repeated-41 leaf

The target is H1 of [the canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/216eaf6abc5eb4aa752f72f3fda887abe2ada88f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.lean), by @jeffreywong7. This is a research proof pending exact stock verification.

Let a=v₂(n) and e=v₄₁(n). Remove 2 and 41 from the prime factors of n. Each remaining prime occurs to the first power. The canonical unitary balance is

    (2^a+1)(41^e+1) ∏(p+1) = 2·2^a·41^e ∏p.

The forced ordinary primes form K={3,5,7,13,127,163,1303,3301,3361}. The binary factor supplies 5, and the successors of 5, 13, 1303 and 3301 supply 3, 7, 163, and both 13 and 127 respectively. On the right each ordinary prime occurs once. Consequently no further successor can supply any of those six ordinary primes. All other ordinary primes exceed 5641.

Suppose 8191 does not divide n. Call an outside prime a leaf if no outside prime divides its successor p+1. The only possible odd prime factors of a leaf successor besides 41 are 1303, 3301 and 3361, each at most once. Thus p+1=2^b·41^c·C with b≥1 and C a subset product of those three primes.

For each nonleaf p choose a single outside q dividing p+1. Distinct p have distinct chosen q by the ordinary supplier uniqueness. The quotient (p+1)/q is even since p and q are odd, so p−1≥2(q−1). For q in {41983,131071,166783}, neither 2q−1 nor 4q−1 is prime. Hence p−1≥6q−2 in these cases. Give each vertex the cost 1/(p−1) and budget 2/(p−1), with budget 4/(3(p−1)) at the three exceptional vertices. For a chosen pair, the budget of p plus the cost of q does not exceed the budget of q. Summing over the injective choice of q cancels all nonleaf budgets. The sum of costs is at most the sum of leaf budgets.

On 1≤b≤25 and 0≤c≤4, the certificate considers all 1000 triples, omitting p≤5641, p=8191 and entries with an explicit proper divisor. The sum of upward-rounded budgets of the survivors, in units of 10⁻¹², is 174505735. Outside this grid use 2/(p−1) ≤ 4/(2^b·41^c·C). Summing two geometric rectangles gives less than 0.000000160. This follows already from ∑1/C ≤ 1007/1000, using C≥1000 for the seven nontrivial products. The total reciprocal cost is less than 175/10⁶.

If X is the outside set, the elementary product bound is

    (1−∑_{p∈X} 1/(p−1)) ∏_{p∈X}(1+1/p) ≤ 1.

This follows by multiplying (1−∑1/p)∏(1+1/p)≤1, or by the cross-multiplied induction in Force8191Euler.lean. Therefore the residual Euler product is at most 1000000/999825. At a≥32 and e≥4 the two special factors contribute at most (1+2⁻³²)(1+41⁻⁴). Multiplying these bounds and the nine known Euler factors gives a rational number strictly below 2. The canonical hypotheses give a≥64 and e a positive multiple of 2²⁰. This contradicts the exact unitary balance and proves 8191 divides n.

Session sess-20261208-1548-a6cb. The numerical certificate and pure arithmetic modules are separate from the canonical import, stock elaboration and publisher claim.
