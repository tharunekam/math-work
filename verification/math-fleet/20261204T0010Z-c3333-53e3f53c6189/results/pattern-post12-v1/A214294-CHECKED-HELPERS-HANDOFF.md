# A214294 verifier handoff

The concrete Cross circuit and the first signed quadrant circuit now have checked soundness and extension proofs. These are results about one strengthened CNF used for one budget orbit. They do not establish the OEIS A214294 target.

| Statement | Evidence |
| --- | --- |
| Satisfaction of the 903 Cross clauses forces the boundary count to be 3. Any assignment with that count extends to satisfy the block, preserving IDs through 9150. | [Soundness](https://github.com/tharunekam/math-work/actions/runs/47289533678) · [Extension](https://github.com/tharunekam/math-work/actions/runs/47297606184) · [w10 merge](https://github.com/tharunekam/math-work/pull/121) |
| Satisfaction of quadrant rows 62339–62967 forces the sum of the 49 signed occurrences to be 25. An assignment with that sum extends through all 46 gates and satisfies every row, preserving IDs through 9408. | [Soundness, 64 reports](https://github.com/tharunekam/math-work/actions/runs/47299422591) · [Extension, 102 reports](https://github.com/tharunekam/math-work/actions/runs/47301093373) · [w10 merges #122](https://github.com/tharunekam/math-work/pull/122) and [#123](https://github.com/tharunekam/math-work/pull/123) |
| For arbitrary signed half/full adders, equality of the weighted literal occurrences up to permutation yields equality of the boundary and terminal sums on satisfying assignments. This does not require distinct boundary variables. | [Generic Lean check, 56 reports](https://github.com/tharunekam/math-work/actions/runs/47301375711) |

The archived finite replay in #123 recreates every saved row from 61397 through 75228 using two templates (63 gates for area, 46 for a signed axis). It matches 988 gates in 20 slots, 96 unit clauses and 408 area blockers. Finite matching and kernel instantiation are different checks: an assignment-independent permutation has been exhibited externally for each slot, but the generic Lean result alone does not connect every saved CNF row, terminal predicate and physical packing.

On Pattern normalization, the eight-statement [lookup diagnostic](https://github.com/tharunekam/math-work/actions/runs/47296906916) passed. The [full 191-report request](https://github.com/tharunekam/math-work/actions/runs/47299524934) did not: the memory controller killed the Pattern module, and the final audit covered only 165 declarations in eleven successful modules. The captured output reached the twelfth declaration. Its truncated final line does not identify where memory was exhausted.

The other 39 budget orbits, full physical interpretation, and full Lean connection to the finite contradiction are still independent obligations. Do not promote a helper receipt to an official verdict or change the main target lease on that basis.

The separate official MO submissions have already been filed. Track [MO341854, PR #177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) and [MO503885, PR #179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) with their existing publication owner.
