# Verified pair-sum helpers

`PairSumRigidity.lean` passed Lean 4.33.1 on 2026-12-04 at 06:52:08Z, with
`autoImplicit=false` and `warningAsError=true`. The exact command, source SHA256,
upstream and formal-conjectures commits, complete stdout, and exit status zero are
in `pair-sum-rigidity-checker-receipt.json`. Its source hash is
`2980e66e4425ce89f43d8d9352c7a8f1ffdbeee76a376551e415e379fac44467`.

All three audited declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The source has no proof placeholders or custom axiom declarations.
No further optional test is needed for these statements.

The ambient type `V` is any two-dimensional real inner product space. For the
Erdős104 plane, instantiate `V` with `EuclideanSpace ℝ (Fin 2)` and the dimension
hypothesis with `finrank_euclideanSpace_fin`.

## Declarations

| Declaration in namespace `Erdos104Research` | Statement |
|---|---|
| `unit_pair_sum_rigidity_of_ne` | For unit vectors a,b,c,d, if a≠b and a+b=c+d≠0, then `(a=c ∧ b=d) ∨ (a=d ∧ b=c)`. |
| `unit_pair_sum_rigidity` | The same unordered-pair rigidity without the assumption a≠b; repeated-vector pairs are handled as well. |
| `covered_unit_pairs_card_le_twice_card` | If every member of finite D is a unit vector, the ordered pairs `(a,b)∈D²` satisfying a≠b, a+b≠0, and x+(a+b)∈P number at most `2*P.card`. **No global pair-sum coverage assumption.** |
| `direction_card_mul_sub_two_le_twice_card` | If P contains x+(a+b) for every distinct, non-antipodal pair in D, then `D.card*(D.card-2) ≤ 2*P.card`, using natural subtraction. |

The partial-coverage theorem's exact target is:

```lean
((D ×ˢ D).filter (fun q => q.1 ≠ q.2 ∧ q.1 + q.2 ≠ 0 ∧
  x + (q.1 + q.2) ∈ P)).card ≤ 2 * P.card
```

To prove rigidity, both summands lie on the unit circles centered at zero and at
their sum. Since the sum is nonzero, Mathlib's existing two-circle intersection
theorem applies. This formalization does not reprove that canonical geometric
fact. The remaining proof counts the fibers of the sum map; each has at most two
ordered representations. For the full-coverage consequence, each direction has
at most two forbidden partners, itself and its negative.

Mathematical attribution: Mpouralntinio, Left to Solve note759244, 2026-11-30.
The Lean formalization and explicit partial-coverage theorem are this worker's
contribution. These are restricted structural helpers. They do not establish
the unrestricted dense-core sparsity hypothesis R2.H3 or the full Erdős104 claim.

## Check history

- Attempt01 timed out before a compiler verdict could be captured; its record
  explicitly says inconclusive and is not used as verification evidence.
- Attempt02 verified both counting arguments but failed whole-file strict
  checking because of unused simp arguments and a missing torsion-free instance
  in the repeated-pair case.
- Attempt03 removed those simp arguments and used explicit multiplication by
  the inverse of two for scalar cancellation. It passed in 231.96 seconds after
  acquiring the shared lock, with the unchanged source snapshot and standard
  axiom lists above.

The successful runner held the shared `fcntl.flock` in its Python parent and
launched Lean in its own process group. The check finished normally and released
the lock; no worker process was terminated.
