# Independent static review of the four-expression replay repair

**PASS for the proposed source repair; native verification remains pending.**

The reviewed candidate has 8,176 bytes and SHA256 `ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a`. I did not contribute to the repair and did not modify or compile it.

## Exact preservation

Starting from the artifact-bound original source at commit `2d4dfef81a3bc2e9c390f38cfac162f1219aac80`, the candidate is exactly the four substitutions in the diagnosis, at source lines 88, 155, 166 and 169. Every other byte is preserved. Imports, definitions, lemma/public theorem statements and line count are unchanged. The entire `theorem OMA.solution` suffix is byte-identical. There are no added declarations, assumptions, axioms, unsafe features or shadowing changes.

The original source and seven other retained evidence files were matched directly to the actual failed ZIP, whose digest is `d3f9710ea839260168f92285b72eed4393ab26775bf883c6a2a2169cdaf4b987`. Its four error locations are exactly the four edited lines. The original native exit is 1 and the official verdict is rejected for failure to compile. Its `sorryAx`-tainted report cannot be reused as proof acceptance.

## The four local obligations

| Line | Replacement | Static type and mathematical check |
|---:|---|---|
| 88 | `Finset.le_sup (f := fun p : ℕ => p) hqfilter` | Fixes the natural-number codomain of the supremum. The explicit identity function is definitionally the original `id`; the membership premise and resulting inequality are unchanged. |
| 155 | `Nat.eq_zero_of_not_pos h` | From `h : ¬ 0 < x / q`, directly supplies the natural equality `x / q = 0`. The existing divisibility cancellation then contradicts `x>0`. |
| 166 | `hend 0 hc.le` | From `hc : U.card = 0`, supplies exactly `U.card ≤ 0`. The local definition `U := T.erase q` identifies this with the induction-hypothesis premise. |
| 169 | `hbefore 0 (Nat.pos_of_ne_zero hc)` | In the nonzero-cardinality branch, supplies exactly `0 < U.card`, definitionally the requested erased-set cardinality. |

The last two edits leave the iterate-zero simplification unchanged. Each replacement supplies the intended local proposition without weakening it. The original maximum-prime induction and its divisibility/positivity hypotheses are preserved.

## Precise theorem scope

The candidate proves a deterministic replay fact under an existing balanced finite-support hypothesis: if `x>0`, every member of a finite set `S` is an odd prime below `L` not dividing `D`, and `x*∏(p+1)=D*∏p`, the prescribed maximum-prime advance has first coordinate `D` after at least `S.card` steps and remains strictly below `D` at every earlier step. It does not assert that such a balanced support exists, prove its parent reduction, or independently settle the full Erdős target.

The actual acceptance gate remains compilation of these exact bytes against the intended target and a clean allowed-axiom audit. This report is static review, not a compiler verdict. The owner branch and all source/guard/workflow files are unchanged by this review.
