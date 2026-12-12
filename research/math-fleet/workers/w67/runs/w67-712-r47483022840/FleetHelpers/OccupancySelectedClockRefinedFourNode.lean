import Mathlib

namespace FleetHelpers.OccupancySelectedClockRefinedFourNode

def m (j : ℕ) : ℕ := 5437*4624^j+6983*484^j

def old (j : ℕ) : ℕ := 184*121^j+167*4^j

theorem step_bound (j : ℕ) : m (j+1) ≤ 4624*m j := by
  simp only [m, pow_succ]
  omega

theorem second_moment : m 1 * 3 = 12420*6889 := by norm_num [m]

theorem fourth_moment_dominance :
    old 2*(12420*6889^2) ≤ m 2*(351*196^2) := by norm_num [old, m]

theorem upper_tail (j : ℕ) : m (j+2)*(2*j+5) ≤ 12420*6889^(j+2) := by
  induction j with
  | zero => norm_num [m]
  | succ j ih =>
    change m (j+2+1)*(2*(j+1)+5) ≤ 12420*6889^(j+2+1)
    calc
      m (j+2+1)*(2*(j+1)+5) ≤ (4624*m (j+2))*(2*(j+1)+5) :=
        Nat.mul_le_mul_right _ (step_bound (j+2))
      _ = m (j+2)*(4624*(2*(j+1)+5)) := by ring
      _ ≤ m (j+2)*(6889*(2*j+5)) := Nat.mul_le_mul_left _ (by omega)
      _ = 6889*(m (j+2)*(2*j+5)) := by ring
      _ ≤ 6889*(12420*6889^(j+2)) := Nat.mul_le_mul_left _ ih
      _ = 12420*6889^(j+2+1) := by rw [pow_succ]; ring

def oldScaled (j : ℕ) : ℕ := 12420*(184*(121*6889)^j+167*(4*6889)^j)
def outerScaled (j : ℕ) : ℕ := (351*5437)*(4624*196)^j

theorem old_scaled_step (j : ℕ) : oldScaled (j+1) ≤ (121*6889)*oldScaled j := by
  simp only [oldScaled, pow_succ]
  omega

theorem outer_dominance (j : ℕ) : oldScaled (j+3) ≤ outerScaled (j+3) := by
  induction j with
  | zero => norm_num [oldScaled, outerScaled]
  | succ j ih =>
    change oldScaled (j+3+1) ≤ outerScaled (j+3+1)
    calc
      oldScaled (j+3+1) ≤ (121*6889)*oldScaled (j+3) := old_scaled_step _
      _ ≤ (4624*196)*oldScaled (j+3) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (4624*196)*outerScaled (j+3) := Nat.mul_le_mul_left _ ih
      _ = outerScaled (j+3+1) := by simp only [outerScaled, pow_succ]; ring

theorem exact_rank14_gain :
    (999165554030904644033680046894 : ℚ) / 10^30 <
      999165554030904675467810318134 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockRefinedFourNode
