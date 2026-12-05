import Std

namespace Fleet687.IntegerCapacity

def collisionSum : List Int → Int
  | [] => 0
  | m :: ms => m * m + collisionSum ms

def shiftedEnergy (k : Int) : List Int → Int
  | [] => 0
  | m :: ms => (m - k) * (m - k - 1) + shiftedEnergy k ms

theorem term_nonnegative (m k : Int) : 0 ≤ (m-k)*(m-k-1) := by
  by_cases h : m ≤ k
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem energy_nonnegative (ms : List Int) (k : Int) : 0 ≤ shiftedEnergy k ms := by
  induction ms with
  | nil => simp [shiftedEnergy]
  | cons m ms ih =>
    exact Int.add_nonneg (term_nonnegative m k) ih

theorem row_le_energy {m : Int} {ms : List Int} (hm : m ∈ ms) (k : Int) :
    (m-k)*(m-k-1) ≤ shiftedEnergy k ms := by
  induction ms with
  | nil => simp at hm
  | cons v vs ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · have hh := energy_nonnegative vs k
      simp only [shiftedEnergy]
      omega
    · have hh := term_nonnegative v k
      have hh' := ih h
      simp only [shiftedEnergy]
      omega

theorem energy_identity (ms : List Int) (k : Int) :
    shiftedEnergy k ms =
      collisionSum ms - (2*k+1)*ms.sum + (ms.length : Int)*k*(k+1) := by
  induction ms with
  | nil => simp [shiftedEnergy, collisionSum]
  | cons m ms ih =>
    simp only [shiftedEnergy, collisionSum, List.sum_cons, List.length_cons, Int.natCast_succ]
    rw [ih]
    grind

/-- One pair-count certificate excludes a maximum row of M simultaneously for
every entry in an integer histogram. -/
theorem all_rows_lt (ms : List Int) (k M : Int) (hk : k < M)
    (budget : collisionSum ms - (2*k+1)*ms.sum + (ms.length : Int)*k*(k+1)
      < (M-k)*(M-k-1)) : ∀ m ∈ ms, m < M := by
  intro m hm
  apply Decidable.byContradiction
  intro h
  have hm' : M ≤ m := by omega
  have h1 := row_le_energy hm k
  rw [energy_identity] at h1
  have h2 := Int.mul_le_mul_of_nonneg_left (show M-k-1 ≤ m-k-1 by omega) (show 0 ≤ M-k by omega)
  have h3 := Int.mul_le_mul_of_nonneg_right (show M-k ≤ m-k by omega) (show 0 ≤ m-k-1 by omega)
  omega

end Fleet687.IntegerCapacity

#print axioms Fleet687.IntegerCapacity.term_nonnegative
#print axioms Fleet687.IntegerCapacity.energy_nonnegative
#print axioms Fleet687.IntegerCapacity.row_le_energy
#print axioms Fleet687.IntegerCapacity.energy_identity
#print axioms Fleet687.IntegerCapacity.all_rows_lt
