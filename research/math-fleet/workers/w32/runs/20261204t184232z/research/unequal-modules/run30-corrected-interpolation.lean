import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Fleet661

theorem interpolation_color_card_lower (H n T : ℕ) (hH : 1 ≤ H)
    (hT : T = (n / H).sqrt + 1) : n ≤ H * T^2 := by
  have hq : n / H < T^2 := by
    simpa only [hT, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n / H)
  have hb := (Nat.div_lt_iff_lt_mul (show 0 < H from hH)).mp hq
  simpa only [Nat.mul_comm] using hb.le

theorem interpolation_color_card_upper (H n T : ℕ) (hH : 1 ≤ H) (hHn : H^2 ≤ n)
    (hT : T = (n / H).sqrt + 1) : H * T^2 ≤ 4*n := by
  have hq : H ≤ n / H := (Nat.le_div_iff_mul_le (show 0 < H from hH)).mpr
    (by simpa only [pow_two] using hHn)
  have hs : 0 < (n / H).sqrt := Nat.sqrt_pos.mpr (by omega)
  have ht : T ≤ 2*(n / H).sqrt := by omega
  have hsquare := Nat.sqrt_le' (n / H)
  have hprod := Nat.mul_le_mul_left H hsquare
  have hdiv : H * (n / H) ≤ n := by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self n H
  calc
    H*T^2 ≤ H*(2*(n/H).sqrt)^2 :=
      Nat.mul_le_mul_left H (Nat.pow_le_pow_left ht 2)
    _ = 4*(H*((n/H).sqrt)^2) := by ring
    _ ≤ 4*(H*(n/H)) := Nat.mul_le_mul_left 4 hprod
    _ ≤ 4*n := Nat.mul_le_mul_left 4 hdiv

theorem interpolation_count_threshold (H M n T X N₀ : ℕ)
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hN : H*N₀ ≤ n)
    (hT : T = (n / H).sqrt + 1) (hX : X = 2*M*T^2) : N₀ ≤ X := by
  have hq : N₀ ≤ n/H := (Nat.le_div_iff_mul_le (show 0 < H from hH)).mpr
    (by simpa only [Nat.mul_comm] using hN)
  have hs : n/H < T^2 := by
    simpa only [hT, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n/H)
  have hx : T^2 ≤ X := by
    simpa only [hX, one_mul] using
      Nat.mul_le_mul_right (T^2) (show 1 ≤ 2*M by omega)
  exact hq.trans (hs.le.trans hx)

theorem interpolation_n_le_X_sq (H M n T X : ℕ)
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hHn : H^2 ≤ n)
    (hT : T = (n / H).sqrt + 1) (hX : X = 2*M*T^2) : n ≤ X^2 := by
  have hHsq : H ≤ n/H := (Nat.le_div_iff_mul_le (show 0 < H from hH)).mpr
    (by simpa only [pow_two] using hHn)
  have hq : n/H < T^2 := by
    simpa only [hT, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n/H)
  have hx : T^2 ≤ X := by
    simpa only [hX, one_mul] using
      Nat.mul_le_mul_right (T^2) (show 1 ≤ 2*M by omega)
  calc
    n ≤ H*T^2 := interpolation_color_card_lower H n T hH hT
    _ ≤ (T^2)*(T^2) := Nat.mul_le_mul_right _ (hHsq.trans hq.le)
    _ ≤ X^2 := by simpa only [pow_two] using Nat.mul_le_mul hx hx

theorem sqrt_log_le_two_mul_sqrt_log_of_le_sq (n X : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X^2) :
    Real.sqrt (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
  have hX : 1 ≤ X := by
    by_contra! hz
    have : X = 0 := by omega
    simp [this] at hnX
    omega
  have hXreal : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnXreal : (n : ℝ) ≤ (X : ℝ)^2 := by exact_mod_cast hnX
  have hlog := Real.log_le_log hnreal hnXreal
  rw [Real.log_pow] at hlog
  have hnon : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXreal
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    Real.log (n : ℝ) ≤ 2 * Real.log (X : ℝ) := by simpa only [Nat.cast_ofNat] using hlog
    _ ≤ 4 * Real.log (X : ℝ) := by linarith only [hnon]
    _ = (2 * Real.sqrt (Real.log (X : ℝ)))^2 := by norm_num [mul_pow, Real.sq_sqrt hnon]

end Fleet661
