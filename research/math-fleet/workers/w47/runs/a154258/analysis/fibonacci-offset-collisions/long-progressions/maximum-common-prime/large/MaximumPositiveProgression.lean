import SevenGridPositiveTransfer
import SevenGridP0Complete
import SevenGridP1Complete
import PositiveSmallComplete

open scoped goldenRatio
namespace A154258.MaximumCommonPrime.Positive
open A154258.SevenGrid A154258.ShiftDifference

private theorem all_phases (ph : Fin 2) (y z u v w : ℕ) :
    GridPoint ph.val y → GridPoint ph.val z → GridPoint ph.val u → GridPoint ph.val v →
    GridPoint ph.val w → y+299992≤z → z≤y+486008 → Within y z 1 u → Within y z 2 v →
    Within y z 3 w → False := by
  fin_cases ph
  · exact P0.phase_excluded
  · exact P1.phase_excluded

/-- Among all positive-index Fibonacci-plus-square shifts, seven cannot form a progression. -/
theorem no_seven {x d : ℕ} (positive : 0 < d)
    (rows : ∀ h : Fin 7, PositiveOff (x + h.val * d)) : False :=
  no_seven_from_certificates all_phases no_seven_through_thirty_million positive rows

/-- No fixed prime (indeed no fixed natural number) is shared by all seven inputs. -/
theorem no_seven_with_fixed_summand (p x d : ℕ) (positive : 0 < d) :
    ¬ ∀ h : Fin 7, ∃ s t : ℕ, (2 ≤ s ∧ 2 ≤ t) ∧
      p + Nat.fib s + Nat.fib t ^ 2 = x + h.val * d :=
  fun rows => no_seven positive (shared_summand_implies_seven rows)

theorem six_consecutive (h : Fin 6) : PositiveOff (2+h.val) := by
  fin_cases h
  · exact ⟨2,2,by decide,by decide⟩
  · exact ⟨3,2,by decide,by decide⟩
  · exact ⟨4,2,by decide,by decide⟩
  · exact ⟨2,3,by decide,by decide⟩
  · exact ⟨5,2,by decide,by decide⟩
  · exact ⟨4,3,by decide,by decide⟩

#print axioms no_seven
#print axioms no_seven_with_fixed_summand
#print axioms six_consecutive
end A154258.MaximumCommonPrime.Positive
