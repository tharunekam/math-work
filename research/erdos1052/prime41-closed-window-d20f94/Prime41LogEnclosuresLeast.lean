import Prime41LogEnclosuresIntegerRotation
import Prime41LogEnclosuresEndpoints

/-! Exact first exponents for the closed Euler window under arbitrary dyadic shifts. -/

namespace Erdos1052.Prime41LogEnclosures

/-- The value h·41^v has a dyadic shift inside the closed Euler interval. -/
def EntersWindow (h v : Nat) : Prop := ∃ i j, ClosedEulerShift h v i j

set_option exponentiation.threshold 800 in
private theorem from_strict_bounds {h v a : Nat} (lo : 2^a < h*41^v)
    (hi : 100000*(h*41^v) < 100006*2^a) : EntersWindow h v := by
  refine ⟨0, a, ?_⟩
  unfold ClosedEulerShift
  simp only [Nat.pow_zero, Nat.mul_one]
  exact ⟨Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_of_lt lo), Nat.le_of_lt hi⟩

/-- Among positive exponents, 1047649 is the first at which a binary shift of 41^v enters. -/
theorem least_unshifted :
    EntersWindow 1 1047649 ∧
    ∀ v, 1 ≤ v → EntersWindow 1 v → 1047649 ≤ v := by
  constructor
  · apply from_strict_bounds (a := 5612834)
    · simpa only [Nat.one_mul] using endpoint_one.1
    · simpa only [Nat.one_mul] using endpoint_one.2.2
  · rintro v hv ⟨i, j, hit⟩
    exact Nat.le_of_not_lt (fun lt => no_earlier_one hv lt i j hit)

/-- Among all natural exponents, 806816 is the first at which a binary shift of 5·41^v enters. -/
theorem least_shifted :
    EntersWindow 5 806816 ∧ ∀ v, EntersWindow 5 v → 806816 ≤ v := by
  constructor
  · exact from_strict_bounds (a := 4322561) endpoint_five.1 endpoint_five.2.2
  · rintro v ⟨i, j, hit⟩
    exact Nat.le_of_not_lt (fun lt => no_earlier_five lt i j hit)

#print axioms least_unshifted
#print axioms least_shifted
end Erdos1052.Prime41LogEnclosures
