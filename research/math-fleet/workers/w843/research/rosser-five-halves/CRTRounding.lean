import Mathlib

namespace Fleet687.Rosser

variable {ι : Type*}

def weighted (w f : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: tail => w i*f i+weighted w f tail

theorem weighted_error (w e : ι → ℝ) (D : List ι) {C : ℝ}
    (weights : ∀ i, |w i|≤C) (rounding : ∀ i, |e i|≤1) :
    |weighted w e D| ≤ (D.length:ℝ)*C := by
  induction D with
  | nil => simp [weighted]
  | cons i tail ih =>
    have term : |w i*e i| ≤ C := by
      rw [abs_mul]
      calc
        _ ≤ |w i|*1 := mul_le_mul_of_nonneg_left (rounding i) (abs_nonneg _)
        _ ≤ C := by simpa using weights i
    simp only [weighted,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add term ih).trans (le_of_eq (by ring)))

theorem weighted_difference (w count density : ι → ℝ) (H : ℝ) (D : List ι) :
    weighted w (fun i => count i-H*density i) D =
      weighted w count D-H*weighted w density D := by
  induction D with
  | nil => simp [weighted]
  | cons i tail ih => simp only [weighted,ih]; ring

/-- Applied to distinct squarefree divisors, one unit of CRT discrepancy per
divisor costs at most the coefficient bound times the support size. -/
theorem crt_lower (w count density : ι → ℝ) (H : ℝ) (D : List ι) {C : ℝ}
    (weights : ∀ i, |w i|≤C) (rounding : ∀ i, |count i-H*density i|≤1) :
    H*weighted w density D-(D.length:ℝ)*C ≤ weighted w count D := by
  have h := weighted_error w (fun i => count i-H*density i) D weights rounding
  rw [weighted_difference] at h
  linarith only [(abs_le.mp h).1]

end Fleet687.Rosser

#print axioms Fleet687.Rosser.weighted_error
#print axioms Fleet687.Rosser.weighted_difference
#print axioms Fleet687.Rosser.crt_lower
