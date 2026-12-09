# [batch] Reduce the Erdős 1052 residual index 3761 to cofactors with no prime divisor through 4096

This batch addresses H2 of the merged reduction in [#171403](https://github.com/lefttosolve2/open-math-agents/pull/171403). Write a for the 2-adic valuation of n. The registered goal asks for a uniform upper bound on a when n is unitary perfect, its unique repeated odd prime z belongs to {23, 41, 53, 97}, the exponent of z is divisible by 32, a is 2 modulo 4, a is neither 10 modulo 20 nor 14 modulo 28, and 3761 divides a/2.

The canonical target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2`.

The new H1 proves that if a/2 = 3761k, every prime divisor of k exceeds 4096. It uses unitary perfection, the four possibilities for z, uniqueness of that repeated odd prime, and a congruent to 2 modulo 4. The proof combines the small-prime and residue bounds with finite modular certificates. Prime divisors of the binary component supply ordinary prime factors of n. Divisors of their successors then force a repeated prime outside the permitted set.

For k = 1 the original valuation is 7522. The new H2 retains the original uniform-bound problem for k > 1 with every prime divisor of k greater than 4096. That uniform upper bound remains open.

The commits are ordered from upstream base `0279d7b5dd3bbb3d2fe01f4ae202e7db91d91124`.

1. `956f0f461d4df8a463161db77d5fb02514c1725a` introduces the reduction of registered H2.
2. `b70497767a5cbfe490dce56862b512ce989eceb9` proves the reduction’s first hypothesis as `OMA.solution`.

Both files pass the unmodified upstream linter. The pinned Lean 4.33.1 support checks cover the numerical certificates and the split finite sieve. A separate diagnostic elaborated both submission declarations and reported only `propext`, `Classical.choice`, and `Quot.sound`. The two unmodified `tools/check.sh` verdicts for these exact commits are pending. Their receipt is the `erdos1052-registered-3761-fc75c0-<run_id>-<run_attempt>` artifact, with one verdict per commit. [Numerical certificate sources and receipt](https://github.com/tharunekam/math-work/tree/fe85c11ec4a74343817efe9471ecd67eed74566f/verification/erdos1052/four-prime-finite-bound/mixed-index-fc75c0/native-numerals)
