import Mathlib

namespace Fleet661

-- Research-only arithmetic interfaces for the support-code proof.
theorem opposite_code_erasure_count (t r e d : ℕ)
    (he : r + e = t) (hd : e < d) : t - r < d := by omega

theorem opposite_code_two_sided_threshold (t i e x d : ℕ)
    (hi : i ≤ t) (hx : x ≤ e) (hsmall : t + e < 2*d) :
    t - i + x < 2*d := by omega

theorem opposite_code_recover_second (t e d : ℕ)
    (hd : d ≤ t) (hsmall : t + e < 2*d) : e < d := by omega

theorem opposite_code_first_moment (m n K C d : ℝ)
    (hm : 0 < m) (hd : 0 < d) (h : m*(n-K)*d ≤ C) :
    n - C/(m*d) ≤ K := by
  have hp : 0 < m*d := mul_pos hm hd
  have h' : n-K ≤ C/(m*d) := (le_div_iff₀ hp).2 (by nlinarith)
  linarith

theorem opposite_code_distance_numerator (q u da db ii : ℂ)
    (ha : da ≠ 0) (hb : db ≠ 0) :
    u*q/da - ii*q/db = q*(u*db-ii*da)/(da*db) := by
  field_simp
  <;> ring

end Fleet661
