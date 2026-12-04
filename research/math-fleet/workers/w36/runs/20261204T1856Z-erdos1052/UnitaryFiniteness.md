# Finiteness with a bounded number of prime factors

## Verified result

The standalone `UnitaryFiniteness.lean` combines the exact upstream unitary-divisor definition, the complete prime-power component bridge, and the proved finite-product theorem. It proves all three statements below without proof holes or added axioms.

1. For every fixed natural `k`, the set
   `{n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}`
   is finite.
2. If a single `k` bounds the number of prime factors of every unitary perfect number, then the complete set of unitary perfect numbers is finite.
3. The full finiteness target is **equivalent** to the existence of such a uniform bound.

The named declarations are `Erdos1052.W36.finite_unitaryPerfect_primeFactor_card_le`, `finite_unitaryPerfect_of_uniform_primeFactor_bound`, and `finite_unitaryPerfect_iff_uniform_primeFactor_bound`.

## Why the reduction is sound

For a unitary perfect `n`, the finset of distinct prime-power components has cardinality `n.primeFactors.card`, consists of positive naturals, has product `n`, and satisfies `∏(q+1)=2∏q`. It therefore belongs to `MathFleet.W36.ProductSolutions 1 2 k` whenever the cardinal bound holds. The general finite-product theorem gives a finite set of possible products, containing all the relevant `n`.

The forward direction of the final equivalence takes the image of a finite set under `n ↦ n.primeFactors.card`; that finite image has an upper bound. The reverse direction uses the bounded-cardinality finiteness result. This equivalence **does not supply the missing uniform bound**.

## Verification

Source SHA256: `c86894ab046b62ae7ec05f0501b810f630bd3ee8ec92ed087a80e2b33e57e3f6`.

Exact command:

```sh
source /workspace/scratch/0cb2449a39b6/lean-env/environment.sh && lean /workspace/scratch/0cb2449a39b6/math-work/research/math-fleet/workers/w36/runs/20261204T1856Z-erdos1052/UnitaryFiniteness.lean
```

Exit status: **0**. Lean and dependency commits are recorded in `UnitaryFiniteness.receipt.json`, together with the full compiler output and hashes of both incorporated source files. Every printed axiom dependency is within `[propext, Classical.choice, Quot.sound]`. A scan outside comments found zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide` tokens.

This is a verified research helper bundle. The full Erdős 1052 theorem remains unresolved, and no official root-submission checker verdict or publication-ready status is claimed.
