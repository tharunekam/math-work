# Exact uniform-support counting identity

`C4UniformCounting.lean` proves

`sum_{T ∈ I.powersetCard t} |{b ∈ B : S b ⊆ T}|`
`= B.card * Nat.choose (I.card - r) (t - r)`

under precisely these mathematical hypotheses:

- Every support `S b` for `b ∈ B` lies in `I`.
- Every such support has cardinality `r`.
- `r ≤ t`.

The index type and anchor type may differ and need not be finite. Only
the specified finite sets are counted. No distinctness or injectivity
of the supports is assumed: repeated supports attached to distinct
indices are correctly counted with their multiplicity. There are no
graph, independent-set, or C4-freeness hypotheses.

The proof expands each filtered cardinality as a sum of zero-one
indicators, swaps the two finite sums, and applies the exact pinned
Mathlib theorem

`Finset.card_filter_powersetCard_subset (S b) I t (hsub b hb) hbt`.

That theorem counts the `t`-element subsets containing a fixed support.
The uniform cardinality assumption makes the answer constant over `B`.
The inspected source is
`audit/mathlib_api/Mathlib_Data_Finset_Powerset.lean`, corresponding to
Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The condition `r ≤ t` is essential for this literal natural-number
formula: if `t < r`, the eligible count is zero, while truncated
subtraction makes `t - r = 0`. That case needs a separate zero-count
statement and is not silently identified with this formula. Empty
families, `r = 0`, and `t > I.card` cause no exception to the stated
identity under its assumptions. No extra `r ≤ I.card` hypothesis is
needed: it follows if `B` is nonempty, while an empty family contributes
zero on both sides.

`UniformCountingAxiomGuard.lean` repeats the full universe-polymorphic
theorem type and requests `#print axioms`. The source contains no proof
placeholder or custom axiom. Compilation and its axiom output remain
the root worker's integration gate; this note does not certify a draft
as kernel-checked.

This identity supplies the vertex term of the finite averaging formula.
It does not count edges, combine the exchange inequality, establish a
fixed exponent saving, or solve `Erdos159.erdos_159`.
