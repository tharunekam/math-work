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

## Milestone 2: complement and coprime multiplicativity verified

The exact upstream-import file now also proves complement involution, closure of unitary divisors under `d ↦ n / d`, complementary-sum invariance, the product-image representation for coprime arguments, and complete-sum multiplicativity.

The candidate was checked with `source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh && lean /workspace/scratch/0cb2449a39b6/lean-env/UnitaryNext.lean` and then copied byte-for-byte to `UnitaryDivisors.lean`. Exit status: **0**. Versions remain those recorded above.

Verified source SHA256: `d9e2f4c5336cdaf4586140ce5ff80b0d6916804d62a3dda2f9077c1a069aad66`.

Complete compiler output:

```text
'Erdos1052.W36.sum_unitaryDivisors_eq_sum_proper_add_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.isUnitaryPerfect_iff_sum_unitaryDivisors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_div_unitaryDivisors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_unitaryDivisors_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Milestone 3: complete prime-power product bridge verified

The final file proves:

```lean
Erdos1052.W36.isUnitaryPerfect_iff_prod_primeFactors :
  Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n
```

The bridge uses the exact pinned upstream definition, with no additional hypotheses. It is valid for every natural `n`, with positivity stated explicitly on the right. The finiteness conjecture and unfinished upstream evenness theorem are never invoked.

Proof structure:

1. Erasing `n` from the complete unitary divisor finset gives precisely the upstream proper unitary divisor finset. This relates the two sums.
2. Complementation `d ↦ n / d` preserves the complete finset and is an involution there.
3. For coprime `a` and `b`, multiplying a unitary divisor of each gives a unitary divisor of `a*b`. The converse follows from `Nat.divisors_mul`; coprimality of `a,b` gives uniqueness through `Nat.Coprime.mul_injOn_divisors`. Thus the sums multiply.
4. For prime `p`, the unitary divisors of `p^k` are exactly `{1,p^k}`. For positive `k`, their sum is `p^k+1`; the exponent-zero case remains the singleton `{1}`.
5. `Nat.multiplicative_factorization` evaluates the complete sum over the prime-power components of a positive `n`. Each exponent on `n.primeFactors` is positive.

Verification command:

```sh
source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh
lean /workspace/scratch/0cb2449a39b6/lean-env/UnitaryFinal.lean
```

Exit status: **0**. The verified candidate is copied byte-for-byte to `UnitaryDivisors.lean`. Lean and dependency versions remain those recorded above. Verified source SHA256: `d0267f82970e866d9c1e0d97f2caee19ecc6dcf18769edf6fcdeadc7bbe1124e`.

Complete compiler output:

```text
'Erdos1052.W36.sum_unitaryDivisors_eq_sum_proper_add_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.isUnitaryPerfect_iff_sum_unitaryDivisors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_div_unitaryDivisors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_unitaryDivisors_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_unitaryDivisors_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_unitaryDivisors_eq_prod_primeFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.isUnitaryPerfect_iff_prod_primeFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All reported theorem dependencies lie within `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or custom axiom occurs. This completes the assigned divisor/product bridge. The root finiteness theorem still requires the separate global argument.

## Milestone 4: finset of distinct prime-power components verified

`primePowerComponents n` is the image of `n.primeFactors` under `p ↦ p ^ n.factorization p`. The new helper theorems establish that this map is injective on the prime factors, the resulting finset has exactly `n.primeFactors.card` elements, every element is greater than one, and its product is `n` when `n` is positive. The product equation characterizing unitary perfection transfers exactly to this finset. The map from positive naturals to these component finsets is also injective.

This makes a unitary perfect number with at most `k` prime factors a product from `MathFleet.W36.ProductSolutions 1 2 k`; the general finite-product theorem can now apply without an informal translation step.

Verification command: `source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh && lean /workspace/scratch/0cb2449a39b6/lean-env/UnitaryComponentsFinal.lean`. Exit status: **0**. The checked 282-line source was copied byte-for-byte to `UnitaryDivisors.lean`. Versions remain those recorded above.

Verified source SHA256: `10957093b1a089b93479de598ca38884db750ccee4063f6ef7e827c3859a44c2`.

Complete compiler output:

```text
'Erdos1052.W36.sum_unitaryDivisors_eq_sum_proper_add_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.isUnitaryPerfect_iff_sum_unitaryDivisors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_div_unitaryDivisors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_unitaryDivisors_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_unitaryDivisors_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.sum_unitaryDivisors_eq_prod_primeFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.isUnitaryPerfect_iff_prod_primeFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.primePowerComponent_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.isUnitaryPerfect_iff_primePowerComponents' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1052.W36.primePowerComponents_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
```
