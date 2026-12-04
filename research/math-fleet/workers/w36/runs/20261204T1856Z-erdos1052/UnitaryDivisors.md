# Unitary divisor API

## Milestone 1: exact complete-sum identity verified

The helper file defines `Erdos1052.W36.unitaryDivisors n` as the complete divisor finset filtered by `Coprime d (n / d)`.

Proved with the exact upstream import:

- Membership characterization and membership of `n` for positive `n`.
- `properUnitaryDivisors n = (unitaryDivisors n).erase n` for positive `n`.
- The complete unitary-divisor sum equals the upstream proper sum plus `n`.
- `IsUnitaryPerfect n ↔ 0 < n ∧ ∑ d ∈ unitaryDivisors n, d = 2 * n`.

Verification command:

```sh
source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh
lean /workspace/scratch/0cb2449a39b6/math-work/research/math-fleet/workers/w36/runs/20261204T1856Z-erdos1052/UnitaryDivisors.lean
```

Exit status: **0**. Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

Verified source SHA256: `01fd5a322e490c0c72b557deb87a08655b9aae3187e0f8cb2398b8141727317a`.

Complete compiler output:

```text
'Erdos1052.W36.sum_unitaryDivisors_eq_sum_proper_add_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.isUnitaryPerfect_iff_sum_unitaryDivisors' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No conjecture or unfinished theorem from the upstream problem is used. This is a helper milestone; the finiteness target remains open.

## Next identities

Complement involution and sum invariance, coprime multiplicativity via `Nat.divisors_mul` and `Nat.Coprime.mul_injOn_divisors`, then prime-power evaluation and `Nat.multiplicative_factorization`.
