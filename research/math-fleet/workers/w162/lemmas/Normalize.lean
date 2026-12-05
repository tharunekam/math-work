import Mathlib

/-! Gaussian-unit absorption and normalization of the coordinates in Størmer's odd-prime case. -/

namespace Stormer

private theorem unit_fourth (u : GaussianIntˣ) : (u : GaussianInt) ^ 4 = 1 := by
  have classify (v : GaussianInt) (hv : v.norm = 1) : v ^ 4 = 1 := by
    obtain ⟨a, b⟩ := v
    change a * a - (-1) * b * b = 1 at hv
    have ha₀ : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
    have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
    have hb₀ : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 1)]
    have hb₁ : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
    interval_cases a <;> interval_cases b <;> norm_num [pow_succ, Zsqrtd.ext_iff] at *
  exact classify _ ((Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr u.isUnit)

/-- Every odd power map on the fourth roots of unity has an explicit inverse. -/
theorem absorb_gaussian_unit (u : GaussianIntˣ) (z : GaussianInt) {p : ℕ} (hp : Odd p) :
    ∃ w : GaussianInt, (u : GaussianInt) * z ^ p = w ^ p := by
  refine ⟨(u : GaussianInt) ^ p * z, ?_⟩
  have h : ∃ k : ℕ, p * p = 4 * k + 1 := by
    obtain ⟨m, hm⟩ := hp
    exact ⟨m * m + m, by rw [hm]; ring⟩
  obtain ⟨k, hk⟩ := h
  rw [mul_pow, ← pow_mul, hk, pow_add, pow_mul, unit_fourth]
  simp

private theorem pow_offset (w d : GaussianInt) (n : ℕ) :
    ∃ v : GaussianInt, (w + d) ^ n = w ^ n + d * v := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v * (w + d) + w ^ n, ?_⟩
    rw [pow_succ, pow_succ, hv]
    ring

private theorem linear_factor (a b : ℤ) (p : ℕ) (hp : Odd p) :
    (a + (if p % 4 = 1 then (1 : ℤ) else -1) * b) ∣
      ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im := by
  let e : ℤ := if p % 4 = 1 then 1 else -1
  let w : GaussianInt := ⟨-e * b, b⟩
  let d : ℤ := a + e * b
  have hzw : (⟨a, b⟩ : GaussianInt) = w + (d : GaussianInt) := by
    ext <;> simp [w, d] <;> ring
  obtain ⟨v, hv⟩ := pow_offset w (d : GaussianInt) p
  rw [← hzw] at hv
  have hzero : (w ^ p).re + (w ^ p).im = 0 := by
    obtain ⟨m, hm⟩ := hp
    by_cases h : p % 4 = 1
    · have he : e = 1 := by simp [e, h]
      have h4 : w ^ 4 = ((-4 * b ^ 4 : ℤ) : GaussianInt) := by
        ext <;> norm_num [w, he, pow_succ] <;> ring
      have hk : p = 4 * (p / 4) + 1 := by omega
      have hpow : w ^ p = ((-4 * b ^ 4 : ℤ) : GaussianInt) ^ (p / 4) * w := by
        conv_lhs => rw [hk, pow_add, pow_mul, h4, pow_one]
      rw [hpow, ← Int.cast_pow]
      simp [w, he] <;> ring
    · have he : e = -1 := by simp [e, h]
      have h4 : w ^ 4 = ((-4 * b ^ 4 : ℤ) : GaussianInt) := by
        ext <;> norm_num [w, he, pow_succ] <;> ring
      have hk : p = 4 * (p / 4) + 3 := by omega
      have hpow : w ^ p = ((-4 * b ^ 4 : ℤ) : GaussianInt) ^ (p / 4) * w ^ 3 := by
        conv_lhs => rw [hk, pow_add, pow_mul, h4]
      rw [hpow, ← Int.cast_pow]
      norm_num [w, he, pow_succ] <;> ring
  refine ⟨v.re + v.im, ?_⟩
  rw [hv]
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]
  change _ = d * _
  linear_combination hzero

end Stormer

#print axioms Stormer.absorb_gaussian_unit
