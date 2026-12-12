import Mathlib

namespace Erdos552

theorem mixed_component_budget
    (M b d e P Z : ℤ)
    (hp : M * b ≤ 2 * P)
    (hz : Z ≤ (d - 1) * b)
    (hc : 2 * (P - Z) ≤ e * d * (d - 1)) :
    (M - 2 * (d - 1)) * b ≤ e * d * (d - 1) := by
  nlinarith

theorem mixed_component_first_concentration
    (M b d e : ℤ) (hd : 0 < d) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hm : d * d ≤ 2 * (M - 2 * (d - 1)))
    (hcap : (M - 2 * (d - 1)) * b ≤ e * d * (d - 1)) :
    b ≤ 2 * e := by
  have h1 := mul_le_mul_of_nonneg_right hm hb
  have h2 : 0 ≤ e * d := mul_nonneg he (le_of_lt hd)
  by_contra! hn
  have h3 := mul_pos (sub_pos.mpr hn) (mul_pos hd hd)
  nlinarith

theorem mixed_component_threshold
    (d C e : ℤ) (hC : 0 ≤ C) (hd : 16 * (C + 1) ≤ d)
    (he : e ≤ C * d) :
    d * d ≤ 2 * (d * d - e - 2 * (d - 1)) := by
  have h1 := mul_nonneg (show 0 ≤ d - 16 * C by omega) (show 0 ≤ d by omega)
  have h2 := mul_nonneg (show 0 ≤ d - 8 by omega) (show 0 ≤ d by omega)
  nlinarith

theorem mixed_component_exterior_degree
    (d C a m : ℤ) (hd : 4 ≤ d) (hC : 1 ≤ C)
    (hm : d * d - 3 * C * d ≤ m)
    (hcap : m - (d - 1) ≤ (d - 1) * a) :
    d - 4 * C ≤ a := by
  by_contra! hn
  have h1 := mul_nonneg (show 0 ≤ d - 4 * C - a by omega)
    (show 0 ≤ d - 1 by omega)
  have h2 := mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ C by omega)
  nlinarith

theorem mixed_component_pair_floor
    (d C a : ℤ) (hC : 0 ≤ C) (hd : 16 * (C + 1) ≤ d)
    (ha : d - 4 * C ≤ a) :
    d * d ≤ 2 * a * (a - 1) := by
  have h1 : 3 * d ≤ 4 * a := by omega
  have h2 : 11 * d ≤ 16 * (a - 1) := by omega
  have hp := mul_le_mul h1 h2 (show 0 ≤ 11 * d by omega)
    (show 0 ≤ 4 * a by omega)
  have hs : 0 ≤ d * d := mul_self_nonneg d
  nlinarith

theorem mixed_component_final_concentration
    (d C a b e : ℤ) (hd : 0 < d) (hC : 0 ≤ C)
    (he : 0 ≤ e) (heb : e ≤ C * d) (hb : 0 ≤ b)
    (ha : d * d ≤ 2 * a * (a - 1))
    (hcap : b * a * (a - 1) ≤ e * (e - 1)) :
    b ≤ 2 * C * C := by
  have hp := mul_le_mul_of_nonneg_right ha hb
  have hq := mul_le_mul heb heb he (mul_nonneg hC (le_of_lt hd))
  by_contra! hn
  have hr := mul_pos (sub_pos.mpr hn) (mul_pos hd hd)
  nlinarith

end Erdos552

#print axioms Erdos552.mixed_component_budget
#print axioms Erdos552.mixed_component_first_concentration
#print axioms Erdos552.mixed_component_threshold
#print axioms Erdos552.mixed_component_exterior_degree
#print axioms Erdos552.mixed_component_pair_floor
#print axioms Erdos552.mixed_component_final_concentration
