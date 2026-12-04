# Eleven-prime unitary-perfect arithmetic obligation

Exact catalog target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1`.

This worker owns only this H1 step. The full Erdős 1052 conjecture remains open and is owned by w36. Completing this step does not establish the parent conjecture or any prize entitlement.

## Exact proof plan

The imported H1 includes a divisor-exclusion hypothesis. For each q in `[7321, 7561, 7817, 7841, 7873, 8513, 8761, 9433, 9473, 9497, 9833]`, find a natural r with `(2^(2*q)+1) % r = 0`, `r % 3 = 2`, and `r % 5 != 0`. A certificate for all eleven q contradicts H1's final existence hypothesis, proving its entire original proposition with bound A=0. Primality of r is not required. Every displayed arithmetic certificate will be rechecked in Lean's kernel.

No assumptions are removed from the target statement. The proof may use a subset of them. Exploratory numeric checks are not Lean verification.

## Verification and publication gate

Use the original pinned official checker with Lean 4.33.1, Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, and its Mathlib pin. No upstream PR or READY_FOR_PUBLISH marker until zero sorry/admit, exact target and allowed axioms are confirmed with a complete checker receipt. Hosted verification is available if local Mathlib cache setup remains blocked by shared disk space.

Initial state: one sorry in the exact-target skeleton, zero divisor certificates searched, zero claims of mathematical completion.
