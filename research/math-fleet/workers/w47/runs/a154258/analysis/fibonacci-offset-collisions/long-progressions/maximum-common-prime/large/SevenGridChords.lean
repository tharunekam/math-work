import SevenGrid
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace A154258.SevenGrid

private theorem within_of_linear {y z k q : ℕ} (order : y≤z) (hk : k≤3)
    (left : (-36:ℤ)<6*((q:ℤ)-y)-(k:ℤ)*((z:ℤ)-y))
    (right : 6*((q:ℤ)-y)-(k:ℤ)*((z:ℤ)-y)<36) : Within y z k q := by
  interval_cases k <;> unfold Within interpolate <;> constructor <;> omega

/-- A real progression with errors below three lattice units must pass the required integer windows. -/
theorem necessary_chord (row : Fin 7 → ℕ) (base step : ℝ)
    (lo : 50000≤step) (hi : step≤81000)
    (nearRow : ∀ i : Fin 7, |base+(i.val:ℝ)*step-(row i:ℝ)|<3) :
    row 0+299992≤row 6 ∧ row 6≤row 0+486008 ∧
    Within (row 0) (row 6) 1 (row 1) ∧ Within (row 0) (row 6) 2 (row 2) ∧
    Within (row 0) (row 6) 3 (row 3) := by
  have e0 := abs_lt.mp (nearRow 0)
  rw [show ((0 : Fin 7).val : ℝ) = 0 by norm_num] at e0
  have e1 := abs_lt.mp (nearRow 1)
  rw [show ((1 : Fin 7).val : ℝ) = 1 by norm_num] at e1
  have e2 := abs_lt.mp (nearRow 2)
  rw [show ((2 : Fin 7).val : ℝ) = 2 by norm_num] at e2
  have e3 := abs_lt.mp (nearRow 3)
  rw [show ((3 : Fin 7).val : ℝ) = 3 by norm_num] at e3
  have e6 := abs_lt.mp (nearRow 6)
  rw [show ((6 : Fin 7).val : ℝ) = 6 by norm_num] at e6
  have leftR : (row 0:ℝ)+299992≤(row 6:ℝ) := by linarith only [e0.1,e0.2,e6.1,e6.2,lo]
  have rightR : (row 6:ℝ)≤(row 0:ℝ)+486008 := by linarith only [e0.1,e0.2,e6.1,e6.2,hi]
  have left : row 0+299992≤row 6 := by exact_mod_cast leftR
  have order : row 0≤row 6 := by omega
  refine ⟨left,by exact_mod_cast rightR,?_,?_,?_⟩
  · apply within_of_linear order (by decide)
    · have h : (-36:ℝ)<6*((row 1:ℝ)-row 0)-1*((row 6:ℝ)-row 0) := by linarith only [e0.1,e0.2,e1.1,e1.2,e6.1,e6.2]
      exact_mod_cast h
    · have h : 6*((row 1:ℝ)-row 0)-1*((row 6:ℝ)-row 0)<36 := by linarith only [e0.1,e0.2,e1.1,e1.2,e6.1,e6.2]
      exact_mod_cast h
  · apply within_of_linear order (by decide)
    · have h : (-36:ℝ)<6*((row 2:ℝ)-row 0)-2*((row 6:ℝ)-row 0) := by linarith only [e0.1,e0.2,e2.1,e2.2,e6.1,e6.2]
      exact_mod_cast h
    · have h : 6*((row 2:ℝ)-row 0)-2*((row 6:ℝ)-row 0)<36 := by linarith only [e0.1,e0.2,e2.1,e2.2,e6.1,e6.2]
      exact_mod_cast h
  · apply within_of_linear order (by decide)
    · have h : (-36:ℝ)<6*((row 3:ℝ)-row 0)-3*((row 6:ℝ)-row 0) := by linarith only [e0.1,e0.2,e3.1,e3.2,e6.1,e6.2]
      exact_mod_cast h
    · have h : 6*((row 3:ℝ)-row 0)-3*((row 6:ℝ)-row 0)<36 := by linarith only [e0.1,e0.2,e3.1,e3.2,e6.1,e6.2]
      exact_mod_cast h

#print axioms necessary_chord
end A154258.SevenGrid
