import Prime41LogEnclosuresBridge
import Prime41LogEnclosuresPowers

/-! Exact base-two logarithm cells for the repeated-41 Euler interval.
The integral power comparisons were proved at the full scale 10^30. -/

namespace Erdos1052.Prime41LogEnclosures

abbrev S : ℕ := 1000000000000000000000000000000
abbrev L : ℕ := 357552004618083693165971307522
abbrev H : ℕ := 321928094887362347870319429489
abbrev W : ℕ := 86559105706133573143891833

/-- The logarithm is in base two on positive arguments. -/
noncomputable def binaryLog (x : ℝ) : ℝ := Real.log x / Real.log 2

theorem cell_41 :
    (L : ℝ) < (S : ℝ) * binaryLog (41 / 32) ∧
    (S : ℝ) * binaryLog (41 / 32) < (L : ℝ) + 1 :=
  log_cell_of_powers (a := 41) (b := 32) (s := S) (k := L) (by decide)
    (by decide) pow_cell_41.1 pow_cell_41.2

theorem cell_5 :
    (H : ℝ) < (S : ℝ) * binaryLog (5 / 4) ∧
    (S : ℝ) * binaryLog (5 / 4) < (H : ℝ) + 1 :=
  log_cell_of_powers (a := 5) (b := 4) (s := S) (k := H) (by decide)
    (by decide) pow_cell_5.1 pow_cell_5.2

theorem cell_cap :
    (W : ℝ) < (S : ℝ) * binaryLog (100006 / 100000) ∧
    (S : ℝ) * binaryLog (100006 / 100000) < (W : ℝ) + 1 :=
  log_cell_of_powers (a := 100006) (b := 100000) (s := S) (k := W) (by decide)
    (by decide) pow_cell_cap.1 pow_cell_cap.2

#print axioms cell_41
#print axioms cell_5
#print axioms cell_cap

end Erdos1052.Prime41LogEnclosures
