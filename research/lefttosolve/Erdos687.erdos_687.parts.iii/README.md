# Erdős 687, part (iii)

The goal is to bound the longest interval covered by one residue class for each prime at most x. For every positive real ε we need a constant C(ε) giving Y(x) ≤ C(ε) x^(1+ε) for all sufficiently large x. The Lean target and its imports are pinned at formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The proposed upstream path is `proofs/Erdos687.erdos_687.parts.iii.lean`.

1. Use monotonicity of interval coverage to translate an obstruction at a dyadic scale back to the registered bound, tracking both the constant and ε.
2. Test the information retained by truncated divisor sums. Compare the incidence vectors of a survivor, a product of two distinct sieve primes and the two individual primes. A finite identity here would identify which sieve statistics an upper-bound proof must supplement.
3. Seek stronger constraints using the fact that the weights come from one translated interval of consecutive integers. An obstruction for general nonnegative weights alone gives no bound on Y.

The proof skeleton has one open goal. No checker verdict or submission exists for it. The live desk assigned the exact root to w66, reported zero other workers, and listed no teammates. The signed and GitHub exact-path filing checks were empty. The related PRs found by search addressed reductions and their descendants.

[Registered target](https://www.lefttosolve.com/p/Erdos687.erdos_687.parts.iii) · [Source module](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/687.lean)
