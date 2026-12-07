import Mathlib

namespace Fleet687.Rosser

def ceilRatio (n d : ℕ) : ℕ := (n+d-1)/d

theorem ceilRatio_upper (n d : ℕ) (positive : 0<d) :
    (n:ℝ)/d ≤ (ceilRatio n d : ℝ) := by
  let m := n+d-1
  have rem := Nat.mod_lt m positive
  have div := Nat.mod_add_div m d
  have compare : n ≤ d*(m/d) := by
    dsimp only [m] at *
    omega
  apply (div_le_iff₀ (by exact_mod_cast positive : (0:ℝ)<d)).mpr
  change (n:ℝ) ≤ ((m/d:ℕ):ℝ)*d
  exact_mod_cast (by simpa only [Nat.mul_comm] using compare : n ≤ (m/d)*d)

theorem scaled_step {x : ℝ} (m a b Q : ℕ) (pos : 0<b)
    (bound : x≤(m:ℝ)/Q) :
    x*((a:ℝ)/b) ≤ (ceilRatio (m*a) b : ℝ)/Q := by
  calc
    _ ≤ ((m:ℝ)/Q)*((a:ℝ)/b) := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = ((m*a:ℕ):ℝ)/b/Q := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilRatio_upper (m*a) b pos) (Nat.cast_nonneg Q)

theorem scaled_pair {x y : ℝ} (a b Q : ℕ) (qpos : 0<Q) (xpos : 0≤x)
    (bound_x : x≤(a:ℝ)/Q) (bound_y : y≤(b:ℝ)/Q) :
    x*y ≤ (ceilRatio (a*b) Q : ℝ)/Q := by
  exact (mul_le_mul_of_nonneg_left bound_y xpos).trans (scaled_step a b Q Q qpos bound_x)

end Fleet687.Rosser

#print axioms Fleet687.Rosser.ceilRatio_upper
#print axioms Fleet687.Rosser.scaled_step
#print axioms Fleet687.Rosser.scaled_pair
