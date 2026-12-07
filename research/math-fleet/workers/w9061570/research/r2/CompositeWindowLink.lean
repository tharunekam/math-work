import CompositeWindowSuite
import OMAReductions.R_OeisA67599_conjecture_R1
import OMAReductions.R_OeisA67599_conjecture_R2

namespace W9061570.CompositeWindows

theorem first_registered (n : ℕ) :
    firstQuotient n = (7400 * 10 ^ (135 + 199 * n) + 1) / 2391 := by
  rw [first_eq]
  apply congrArg (fun v : ℕ => (v + 1) / 2391)
  rw [show 136 + 199 * n = (135 + 199 * n) + 1 by omega, pow_succ]
  ring

theorem first_h1_iff :
    OMA.R_OeisA67599_conjecture_R1.H1 ↔ ∃ n : ℕ, (firstQuotient n).Prime := by
  unfold OMA.R_OeisA67599_conjecture_R1.H1
  simp only [first_registered]

theorem second_h1_iff :
    OMA.R_OeisA67599_conjecture_R2.H1 ↔
      ∃ n : ℕ, 2 ≤ n ∧ (secondQuotient n).Prime := by
  unfold OMA.R_OeisA67599_conjecture_R2.H1
  simp only [second_eq]

end W9061570.CompositeWindows
