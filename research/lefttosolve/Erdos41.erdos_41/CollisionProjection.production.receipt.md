# Hosted green certificate for the repaired collision projection

[Verification job 145675030948](https://github.com/tharunekam/math-work/actions/runs/47520032756/job/145675030948) passed at research checkout `39781221b8b1d6859a0f6074ffea5e1b85cc4403`. It used Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The production source includes the Finset cardinality bridge committed at `7df0074a625a768f0c0fb667837db1c3cd1c901e`.

The workflow used the pinned compiler as follows:

```sh
"$leanbin" -Dexponentiation.threshold=32768 -o CollisionProjection.olean CollisionProjection.lean
```

Complete module digest and compiler output:

```text
Compiling CollisionProjection
e20fe5b552f037b069a3aa39171d5865d3bb9579b7e71b8d4319f556b33351d8  CollisionProjection.lean
'Erdos41.ColoredCollision.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.ColoredCollision.collision_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.ColoredCollision.strict_endpoint_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The module compilation exited zero. The workflow also completed its aggregate theorem-axiom audit and the entire verify job returned success. The certificate is for the three colored-collision structural theorems, not the unrestricted density claim.
