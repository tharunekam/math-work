import Mathlib

/-! Arithmetic bridges from an explicitly supplied real prime window. -/

namespace Fleet687.PrimeWindows

open Filter

def Window (exponent : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ exponent

def EpsilonWindows : Prop := ∀ ε : ℝ, 0 < ε → Window (1 / 2 + ε)

theorem natural_gap_of_window {a b : ℕ} (hb : 0 < b)
    (window : Window ((a : ℝ) / b)) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ b ≤ n ^ a := by
  have cofinal : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [cofinal.eventually window] with n hn
  obtain ⟨p, hp, hnp, hle⟩ := hn
  have lt : n < p := by exact_mod_cast hnp
  refine ⟨p, hp, lt, ?_⟩
  have bound : ((p - n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((a : ℝ) / b) := by
    rw [Nat.cast_sub lt.le]
    linarith
  have nonzero : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have power : ((n : ℝ) ^ ((a : ℝ) / b)) ^ b = (n : ℝ) ^ a := by
    calc
      _ = (n : ℝ) ^ (((a : ℝ) / b) * b) := by
        rw [Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
      _ = _ := by rw [div_mul_cancel₀ _ nonzero, Real.rpow_natCast]
  have raised := pow_le_pow_left₀ (Nat.cast_nonneg (p - n) : (0 : ℝ) ≤ _) bound b
  rw [power] at raised
  exact_mod_cast raised

theorem natural_gap_of_epsilon {a b : ℕ} (hb : 0 < b)
    (half : (1 : ℝ) / 2 < (a : ℝ) / b) (windows : EpsilonWindows) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ b ≤ n ^ a := by
  apply natural_gap_of_window hb
  have win := windows (((a : ℝ) / b) - 1 / 2) (sub_pos.mpr half)
  have exponent : (1 : ℝ) / 2 + ((a : ℝ) / b - 1 / 2) = (a : ℝ) / b := by ring
  simpa only [exponent] using win

/-- A short prime interval supplies a survivor simultaneously for all smaller primorials. -/
theorem primorial_window_of_gap {a b : ℕ} (hb : 0 < b)
    (gap : ∀ᶠ s : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ s < p ∧ (p - s) ^ b ≤ s ^ a) :
    ∀ᶠ s : ℕ in atTop, ∀ x y : ℕ, x ≤ s → s ^ a ≤ y ^ b →
      ∃ m ∈ Finset.Icc 1 y, (s + m).Coprime (primorial x) := by
  filter_upwards [gap] with s hs
  obtain ⟨p, hp, hsp, bound⟩ := hs
  intro x y hxs hsy
  have length : p - s ≤ y := (Nat.pow_le_pow_iff_left hb.ne').mp (bound.trans hsy)
  refine ⟨p - s, Finset.mem_Icc.mpr ⟨by omega, length⟩, ?_⟩
  have point : s + (p - s) = p := by omega
  rw [point]
  exact hp.coprime_iff_not_dvd.mpr fun divides =>
    (not_le.mpr (hxs.trans_lt hsp)) (hp.dvd_primorial_iff.mp divides)

end Fleet687.PrimeWindows

#print axioms Fleet687.PrimeWindows.natural_gap_of_window
#print axioms Fleet687.PrimeWindows.natural_gap_of_epsilon
#print axioms Fleet687.PrimeWindows.primorial_window_of_gap
