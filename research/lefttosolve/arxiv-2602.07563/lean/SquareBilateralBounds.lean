import SquareCap

noncomputable section

namespace WastlundSquareBilateral

open WastlundSquareQueue

/-- Reverse triangle bound on the whole punctured disk about the first pole.
Unlike the interior square cap, no sign condition on the real part of w is needed. -/
theorem pivot {k i d : ℝ} (w : ℂ) (hd : 1 ≤ d) (hdi : d ≤ i) (hik : i+1 ≤ k)
    (hw : (14/5:ℝ)*k*(k-1) ≤ ‖w‖) :
    (14/5:ℝ)*d*(k-i)-1 ≤ ‖squareHold k i d w‖ := by
  have hi : 0 < i := by linarith
  have hk : 0 < k := by linarith
  have hki : 0 ≤ k-i := by linarith
  have hh : 0 ≤ d*(k-i) := mul_nonneg (by linarith) hki
  have h₁ : 0 ≤ 1-d/i := sub_nonneg.mpr ((div_le_one hi).mpr hdi)
  have h₂ : 1-d/i ≤ 1 := by have := div_nonneg (by linarith : 0 ≤ d) hi.le; linarith
  have h₃ : 0 ≤ d*(k-i)/(i*k) := div_nonneg hh (mul_pos hi hk).le
  have hb : (14/5:ℝ)*(i*k) ≤ ‖w‖ := by
    apply le_trans _ hw
    nlinarith [mul_nonneg hk.le (by linarith : 0 ≤ k-1-i)]
  have hb' := mul_le_mul_of_nonneg_left hb h₃
  have he : d*(k-i)/(i*k)*((14/5:ℝ)*(i*k))=(14/5:ℝ)*d*(k-i) := by
    field_simp <;> ring
  rw [he] at hb'
  let a : ℝ := 1-d/i
  let b : ℝ := d*(k-i)/(i*k)
  have hx : (b:ℂ)*w = squareHold k i d w - (a:ℂ) := by unfold squareHold a b; ring
  have htr := norm_sub_le (squareHold k i d w) (a:ℂ)
  rw [← hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₃,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₁] at htr
  change b*‖w‖ ≤ ‖squareHold k i d w‖ + a at htr
  dsimp [a,b] at htr
  linarith

def q (l : ℝ) : ℕ → ℝ
  | 0 => 1
  | d+1 => (10/(13*l))*(20/(87*l))^d

theorem positive {l : ℝ} (hl : 0 < l) (d : ℕ) : 0 < q l d := by
  cases d with
  | zero => exact zero_lt_one
  | succ d => simp only [q]; positivity

/-- Uniform majorant ratios, with equality in the two critical transitions
(l,d)=(1,1),(1,2). All later transitions have slack. -/
theorem ratios (l d : ℕ) (hl : 1 ≤ l) (hd : 1 ≤ d) :
    ((l:ℝ)/(l+1))^d + (if d=1 then (13/10:ℝ)*l else (87/20:ℝ)*l) ≤
      (14/5:ℝ)*d*l-1 := by
  have hlr : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlp : 0 < (l:ℝ)+1 := by linarith
  have hle : (l:ℝ)/(l+1) ≤ 1 := (div_le_one hlp).mpr (by linarith)
  have hp : ((l:ℝ)/(l+1))^d ≤ 1 := by
    simpa using pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hlp.le) hle d
  by_cases hd1 : d=1
  · subst d
    by_cases hl1 : l=1
    · subst l; norm_num
    · have hl2 : (2:ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
      simp only [if_pos rfl, if_true, Nat.cast_one, one_mul, mul_one, pow_one]
      linarith
  · simp only [if_neg hd1]
    by_cases hl1 : l=1
    · subst l
      by_cases hd2 : d=2
      · subst d; norm_num
      · have h3 : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
        norm_num at hp ⊢
        linarith
    · have hl2 : (2:ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
      have hd2 : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hd2) (Nat.cast_nonneg l)]

/-- The triangular terminal tail is uniformly dominated by a geometric
series of sum 870/871. -/
theorem tail (p : ℕ → ℂ) (hp : ∀ d, ‖p (d+1)‖ ≤ q 1 (d+1)) (N : ℕ) :
    ‖tailSum p N‖ ≤ (870/871:ℝ)*(1-(20/87:ℝ)^N) := by
  induction N with
  | zero => simp [tailSum]
  | succ n ih =>
    calc
      _ ≤ ‖tailSum p n‖ + ‖p (n+1)‖ := norm_add_le _ _
      _ ≤ (870/871:ℝ)*(1-(20/87:ℝ)^n) + q 1 (n+1) := add_le_add ih (hp n)
      _ = _ := by simp only [q, mul_one, pow_succ]; ring

end WastlundSquareBilateral
