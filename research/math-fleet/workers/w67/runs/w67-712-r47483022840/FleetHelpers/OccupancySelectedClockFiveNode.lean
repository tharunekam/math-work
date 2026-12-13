import Mathlib

namespace FleetHelpers.OccupancySelectedClockFiveNode

def m (j : ℕ) : ℕ := 425*4^j+352*25^j

def old (j : ℕ) : ℕ := 5437*4624^j+6983*484^j

theorem step_bound (j : ℕ) : m (j+1) ≤ 25*m j := by
  simp only [m, pow_succ]
  omega

theorem second_moment : m 1 * 3 = 875*36 := by norm_num [m]

theorem fourth_moment : m 2 * 5 = 875*36^2 := by norm_num [m]

theorem fourth_moment_dominance :
    old 2*(875*36^2) ≤ m 2*(12420*6889^2) := by norm_num [old, m]

theorem upper_tail (j : ℕ) : m (j+2)*(2*j+5) ≤ 875*36^(j+2) := by
  induction j with
  | zero => norm_num [m]
  | succ j ih =>
    change m (j+2+1)*(2*(j+1)+5) ≤ 875*36^(j+2+1)
    calc
      m (j+2+1)*(2*(j+1)+5) ≤ (25*m (j+2))*(2*(j+1)+5) :=
        Nat.mul_le_mul_right _ (step_bound (j+2))
      _ = m (j+2)*(25*(2*(j+1)+5)) := by ring
      _ ≤ m (j+2)*(36*(2*j+5)) := Nat.mul_le_mul_left _ (by omega)
      _ = 36*(m (j+2)*(2*j+5)) := by ring
      _ ≤ 36*(875*36^(j+2)) := Nat.mul_le_mul_left _ ih
      _ = 875*36^(j+2+1) := by rw [pow_succ]; ring

def oldScaled (j : ℕ) : ℕ := 875*(5437*(4624*36)^j+6983*(484*36)^j)
def outerScaled (j : ℕ) : ℕ := (12420*352)*(25*6889)^j

theorem old_scaled_step (j : ℕ) : oldScaled (j+1) ≤ (4624*36)*oldScaled j := by
  simp only [oldScaled, pow_succ]
  omega

theorem outer_dominance (j : ℕ) : oldScaled (j+3) ≤ outerScaled (j+3) := by
  induction j with
  | zero => norm_num [oldScaled, outerScaled]
  | succ j ih =>
    change oldScaled (j+3+1) ≤ outerScaled (j+3+1)
    calc
      oldScaled (j+3+1) ≤ (4624*36)*oldScaled (j+3) := old_scaled_step _
      _ ≤ (25*6889)*oldScaled (j+3) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (25*6889)*outerScaled (j+3) := Nat.mul_le_mul_left _ ih
      _ = outerScaled (j+3+1) := by simp only [outerScaled, pow_succ]; ring

theorem exact_rank14_gap5_gain :
    (997680192473535377757948709015 : ℚ) / 10^30 <
      997680192473535377797500196422 / 10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554031060455700813552199 : ℚ) / 10^30 <
      999165554031060455859716485797 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockFiveNode
