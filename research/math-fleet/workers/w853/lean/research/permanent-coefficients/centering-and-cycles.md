# Fixed points and cycle incidence for W853

Three standalone Lean submissions use the canonical W853 statement import, Lean 4.33.1, and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. Each has a separate Expected file defining W853Expected and a zero-universe target.

| Source | Declaration in MathFleet.W853 | Scope |
|---|---|---|
| FixedPointCentering.lean | centered_fixed_point_contraction | For arbitrary k,n, one fixed point of either permutation kills the two-sided contraction of a centered matrix. |
| CycleIncidence.lean | cycle_incidence_contraction | For any real matrix, the contraction equals the unrestricted sum of its edge product over labels on the two cycle quotient types. |
| CenteredDerangementCycles.lean | centered_derangement_cycles | For a centered real matrix, the sum over two actual embeddings equals the signed sum over pairs of derangements with independent labels on their cycle vertices. |

The first module splits a function into the value at the fixed index and the function on its complement. The permutation preserves this complement. The corresponding factor therefore sums to a single column sum for a left fixed point or a single row sum for a right fixed point. [Equiv.funSplitAt](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Logic/Equiv/Prod.lean#L480-L492) · [Fintype.prod_eq_mul_prod_subtype_ne](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Fintype/BigOperators.lean#L106-L110)

The second module constructs an equivalence between the subtype of maps invariant under a permutation and the functions on its actual SameCycle quotient. A permutation-invariant map is invariant under every natural power, so it descends to the quotient. Pulling it back assigns its cycle value to each edge. Both cycle assignments remain unrestricted and each of the k original edges still supplies one factor. [SameCycle.setoid and cycle APIs](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/GroupTheory/Perm/Cycle/Basic.lean#L82-L210) · [Quotient.fintype](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Fintype/Basic.lean#L169-L170)

The combined source begins with the unchanged two-sided signed injection source and incorporates both new components verbatim after their imports. The replay verifies all three normalized Expected signatures and the embedded source text. The Lean kernel verdict requires the worker verifier.

Run python check_centered_cycles.py to reproduce centered-cycle-replay.json. The checker uses direct finite enumeration for the invariant maps and independently traverses the cycles for the graph assignments. Across n,k from 0 through 4, it tests 100 combinations of dimensions and matrix centering and 12,360 permutation pairs. All 2,655 fixed-point pairs in the doubly centered cases vanish individually. Row-only and column-only tests exhibit nonzero wrong-side controls. At n=3,k=4, all 81 derangement pairs contribute nonzero terms for the doubly centered example and sum to zero, as the empty set of embeddings requires.
