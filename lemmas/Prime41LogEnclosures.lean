import Prime41LogEnclosuresBridge
import Prime41LogPowerEliminators

/-! Exact base-two logarithm cells for the repeated-41 Euler interval.
The integral power comparisons were proved at the full scale 10^30. -/

namespace Erdos1052.Prime41LogEnclosures

abbrev S : ℕ := 1000000000000000000000000000000
abbrev L : ℕ := 357552004618083693165971307522
abbrev H : ℕ := 321928094887362347870319429489
abbrev W : ℕ := 86559105706133573143891833

/-- The logarithm is in base two on positive arguments. -/
noncomputable def binaryLog (x : ℝ) : ℝ := Real.log x / Real.log 2

private def realCell (a b s k _u : ℕ) : Prop :=
  (k : ℝ) < (s : ℝ) * binaryLog ((a : ℝ) / (b : ℝ)) ∧
  (s : ℝ) * binaryLog ((a : ℝ) / (b : ℝ)) < (k : ℝ) + 1

private theorem realCellRule : PowerCellRule realCell := by
  intro a b s k u ha hb hu h
  apply log_cell_of_powers ha hb h.1
  rw [← hu]
  exact h.2

theorem cell_41 :
    (L : ℝ) < (S : ℝ) * binaryLog (41 / 32) ∧
    (S : ℝ) * binaryLog (41 / 32) < (L : ℝ) + 1 := by
  simpa only [realCell, S, L, Nat.cast_ofNat] using use_pow_cell_41 realCell realCellRule

theorem cell_5 :
    (H : ℝ) < (S : ℝ) * binaryLog (5 / 4) ∧
    (S : ℝ) * binaryLog (5 / 4) < (H : ℝ) + 1 := by
  simpa only [realCell, S, H, Nat.cast_ofNat] using use_pow_cell_5 realCell realCellRule

theorem cell_cap :
    (W : ℝ) < (S : ℝ) * binaryLog (100006 / 100000) ∧
    (S : ℝ) * binaryLog (100006 / 100000) < (W : ℝ) + 1 := by
  simpa only [realCell, S, W, Nat.cast_ofNat] using use_pow_cell_cap realCell realCellRule

#print axioms cell_41
#print axioms cell_5
#print axioms cell_cap

end Erdos1052.Prime41LogEnclosures
