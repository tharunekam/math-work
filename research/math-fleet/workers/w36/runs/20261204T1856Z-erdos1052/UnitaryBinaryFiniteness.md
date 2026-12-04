# Erdős 1052: exact binary-exponent finiteness reduction

## Status

The standalone source `UnitaryBinaryFiniteness.lean` compiles against the exact upstream `FormalConjectures.ErdosProblems.«1052»` import. The final checker exited zero with no warnings or errors. All 37 printed axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The source has no `sorry`, `admit`, custom `axiom`, `unsafe`, or `native_decide` tokens outside comments.

The unrestricted Erdős 1052 finiteness theorem remains unresolved. This file proves exact conditional reductions and bounded-exponent cases; it does not prove a uniform bound on the binary exponent.

Source SHA256: `21d6b24c85a7ba9200e976e05ee047ac1ff2f4f1c90bee14efc6bd7babfa8947`. The file has 820 lines and 36266 bytes.

## Exact upstream consequences

All new theorems below use `Erdos1052.IsUnitaryPerfect` directly and are in namespace `Erdos1052.W36`.

```lean
theorem primeFactor_card_le_binary_exponent_add_two
    {n : ℕ} (hn : IsUnitaryPerfect n) :
    n.primeFactors.card ≤ n.factorization 2 + 2

theorem finite_unitaryPerfect_binary_exponent_le (A : ℕ) :
    {n : ℕ | IsUnitaryPerfect n ∧ n.factorization 2 ≤ A}.Finite

theorem finite_unitaryPerfect_binary_exponent_eq (a : ℕ) :
    {n : ℕ | IsUnitaryPerfect n ∧ n.factorization 2 = a}.Finite

theorem finite_unitaryPerfect_of_uniform_binary_exponent_bound (A : ℕ)
    (hbound : ∀ n : ℕ, IsUnitaryPerfect n → n.factorization 2 ≤ A) :
    {n : ℕ | IsUnitaryPerfect n}.Finite

theorem finite_unitaryPerfect_iff_uniform_binary_exponent_bound :
    {n : ℕ | IsUnitaryPerfect n}.Finite ↔
      ∃ A : ℕ, ∀ n : ℕ, IsUnitaryPerfect n → n.factorization 2 ≤ A
```

The file also proves the concrete bridge to the existing fixed-exponent solution family:

```lean
theorem mem_binaryBalanceNumbers_of_isUnitaryPerfect
    {n : ℕ} (hn : IsUnitaryPerfect n) :
    n ∈ UnitaryPerfectResearch.BinaryBalanceNumbers (n.factorization 2)
```

## Proof mechanism

Write `a = n.factorization 2` and define the finite set of complete odd prime powers

```lean
oddPrimePowerComponents n =
  (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)
```

The earlier injectivity theorem for complete prime powers shows that its cardinal is exactly `(n.primeFactors.erase 2).card`; no multiplicities are lost by this image. Independent evenness proves that 2 is a prime divisor of every unitary-perfect n and that a is positive. Hence the number of all prime divisors is one more than the number of odd components. The previously checked n = 1 case is excluded by that same independent argument.

The exact divisor-product formula and the prime-power factorization of n give both identities:

```text
n = 2^a * product(q in oddPrimePowerComponents n, q)
(2^a + 1) * product(q in oddPrimePowerComponents n, q + 1)
  = 2^(a + 1) * product(q in oddPrimePowerComponents n, q)
```

Every q in that set is odd. `component_count_le_binary_budget` therefore bounds its cardinal by a + 1, giving `n.primeFactors.card ≤ a + 2`. If a ≤ A, the already proved `finite_unitaryPerfect_primeFactor_card_le (A + 2)` contains every number in the requested bounded-exponent set. This proves its finiteness without changing the exact upstream predicate.

For the forward direction of the final equivalence, the image of a finite set under `fun n => n.factorization 2` is finite and bounded above. For the reverse direction, apply the bounded-exponent theorem with the supplied uniform bound.

## Standalone dependency assembly

The file contains the previously verified declarations it needs, so checking it does not require local helper `.olean` files. It combines `UnitaryFiniteness.lean`, `BinaryBudget.lean`, the independent-evenness declarations from `UnitaryEvenness.lean`, the integer decomposition prefix from `UnitaryStructure.lean`, and the final `OddFactorSolutions` section from `FixedBinaryExponent.lean`, followed by the new exact bridge. The original stable sources were left unchanged. The receipt records their hashes.

No proof calls the unfinished upstream root theorem or the unfinished upstream evenness theorem. The axiom audit confirms that no such dependency entered through the included declarations.

## Verification

```bash
source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh && lean /workspace/scratch/0cb2449a39b6/math-work/research/math-fleet/workers/w36/runs/20261204T1856Z-erdos1052/UnitaryBinaryFiniteness.lean
```

Exit status: **0**. Lean: **4.33.1**, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.

`UnitaryBinaryFiniteness.receipt.json` includes the exact executed command, source and dependency hashes, base commits, complete stdout/stderr, and all 37 parsed axiom reports. The official root-solution checker was not run, since an unrestricted proof of the root theorem has not been constructed.

## Precise remaining obstruction

The remaining proposition is:

```lean
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ A
```

No unconditional witness A has been supplied. The inequality `n.primeFactors.card ≤ n.factorization 2 + 2` grows with the unknown binary exponent, so it cannot bound that exponent. Finiteness for every fixed or bounded exponent does not establish finiteness of the union over all natural exponents. The existing odd-component supplier constraints and the existence of an odd prime with exponent one also provide no proved upper bound for the binary exponent or for all odd prime factors. Further progress requires a new unconditional global bound, or another argument that proves the full root finiteness directly.
