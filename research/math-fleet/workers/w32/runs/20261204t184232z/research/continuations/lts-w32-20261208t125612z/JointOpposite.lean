import Mathlib

namespace Fleet661

-- Research-only algebraic interfaces. Not compiled in this environment.
theorem joint_opposite_norm_expansion
    (r s x y u v h k : ℤ) :
    (r*x+s*y-(r*u-s*v))^2 + (r*y-s*x-(r*v+s*u))^2 -
      ((r*x+s*y-(r*h-s*k))^2 + (r*y-s*x-(r*k+s*h))^2) =
    (r^2+s^2)*(u^2+v^2-h^2-k^2) -
      2*((r^2-s^2)*(x*(u-h)+y*(v-k))+
        2*r*s*(y*(u-h)-x*(v-k))) := by
  ring

theorem joint_opposite_extra_factor_budget
    (W J E P U T D R : ℝ)
    (hJ : 0 ≤ J) (hE : 0 < E) (hT : 0 ≤ T)
    (hD : D = P * E) (hJP : J * P ≤ U)
    (hWR : W * E ≤ J * R) (hR : R ≤ 4 * D * T) :
    W ≤ 4 * U * T := by
  have h : W * E ≤ (4 * U * T) * E := calc
    W * E ≤ J * R := hWR
    _ ≤ J * (4 * D * T) := mul_le_mul_of_nonneg_left hR hJ
    _ = (J * P) * (4 * T * E) := by rw [hD]; ring
    _ ≤ U * (4 * T * E) :=
      mul_le_mul_of_nonneg_right hJP (by positivity)
    _ = (4 * U * T) * E := by ring
  exact (mul_le_mul_right hE).mp h

theorem joint_opposite_far_threshold
    (W F U T : ℝ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hT : 0 ≤ T)
    (hW : W ≤ 4 * U * T) (hFD : F ≤ U * T) :
    W * F ≤ 4 * U^2 * T^2 := by
  calc
    W * F ≤ (4 * U * T) * F := mul_le_mul_of_nonneg_right hW hF
    _ ≤ (4 * U * T) * (U * T) :=
      mul_le_mul_of_nonneg_left hFD (by positivity)
    _ = 4 * U^2 * T^2 := by ring

end Fleet661
