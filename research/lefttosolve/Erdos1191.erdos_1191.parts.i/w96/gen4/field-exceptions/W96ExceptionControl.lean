import W96IndexedExceptions

/-! A three-mark control for the exceptional-pair index, including all doubles. -/

namespace W96ExceptionControl

open W96AffineFieldGraph W96IndexedExceptions

private def mark (i : ℕ) : ℕ := (#[0, 1, 3] : Array ℕ)[i]!
private def rank (i : ℕ) : ℕ := (#[0, 1, 3, 1, 2, 4, 3, 4, 5] : Array ℕ)[i]!
private def key (i : ℕ) : ℕ := (#[0, 1, 2, 3, 4, 6] : Array ℕ)[i]!
private def lower (i : ℕ) : ℕ := (#[0, 0, 1, 0, 1, 3] : Array ℕ)[i]!
private def accept (_ : ℕ) : Bool := true

theorem control_sidon : IsSidon {x : ℕ | x ∈ (List.range 3).map mark} := by
  apply sidon_checked (ne := 3) (last := 5) mark mark rank key lower accept ∅
  · intro a ha
    exact False.elim ha
  · intro x hx
    exact Or.inr hx
  · intro t _ a ha
    exact False.elim ha
  · exact block_of_all (adjacent key) 0 5 (by decide +kernel)
  · intro e
    fin_cases e <;> exact block_of_all _ 0 3 (by decide +kernel)

end W96ExceptionControl
