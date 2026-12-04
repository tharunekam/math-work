# Bounded-factor product equations

## Checked milestone 1

Two helper lemmas are complete in BoundedFactors.lean:

- `one_sub_sum_le_prod`: for rational factors in [0,1], 1 minus the sum of their deficits is at most their product.
- `prod_nat_lt_prod_succ`: a nonempty finite set of positive naturals has strictly smaller product than the product of their successors.

Compiler: Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

Command from the pinned Formal Conjectures checkout after sourcing lean-env/environment.sh (including its explicit LEAN_PATH):

```sh
lean /workspace/scratch/0cb2449a39b6/math-work/research/math-fleet/workers/w36/runs/20261204T1856Z-erdos1052/BoundedFactors.lean
```

Exit status: 0. Complete stdout:

```text
'MathFleet.W36.one_sub_sum_le_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathFleet.W36.prod_nat_lt_prod_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No sorry/admit/custom axioms occur in this file.

## Remaining generic theorem

For every A > 0, arbitrary natural B and fixed k, there are finitely many finite sets s of positive naturals satisfying s.card ≤ k and

A * ∏ q ∈ s, (q + 1) = B * ∏ q ∈ s, q.

If B ≤ A, the second helper forces s = ∅. If A < B, substitute f(q)=q/(q+1) in the first helper to show some q < B*k. Erasing q leaves the same type of equation with A'=A*(q+1), B'=B*q and a smaller cardinality bound. The induction therefore has a finite union of finite images.

This is a bounded-cardinality result only. It does not establish a uniform bound on the number of prime factors of unitary perfect numbers and does not solve Erdős 1052.

