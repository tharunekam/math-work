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
    ext <;> simp [w, d]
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
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      simp [w, he]
    · have he : e = -1 := by simp [e, h]
      have h4 : w ^ 4 = ((-4 * b ^ 4 : ℤ) : GaussianInt) := by
        ext <;> norm_num [w, he, pow_succ] <;> ring
      have hk : p = 4 * (p / 4) + 3 := by omega
      have hpow : w ^ p = ((-4 * b ^ 4 : ℤ) : GaussianInt) ^ (p / 4) * w ^ 3 := by
        conv_lhs => rw [hk, pow_add, pow_mul, h4]
      rw [hpow, ← Int.cast_pow]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      norm_num [w, he, pow_succ]; ring
  refine ⟨v.re + v.im, ?_⟩
  rw [hv]
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]
  change _ = d * _
  linear_combination hzero

private theorem unit_linear_factor (a b : ℤ) (p : ℕ) (hp : Odd p)
    (hF : ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im = 1) :
    a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = 1 ∨
    a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = -1 := by
  have hd := linear_factor a b p hp
  rw [hF] at hd
  have hu := isUnit_iff_dvd_one.mpr hd
  exact Int.isUnit_eq_one_or hu

private theorem sum_mod_four (z : GaussianInt) (h : Even z.im) (p : ℕ) :
    ∃ k : ℤ, (z ^ p).re + (z ^ p).im = (z.re + z.im) ^ p + 4 * k := by
  obtain ⟨t, ht⟩ := h
  induction p with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * (z.re + z.im) - (z ^ n).im * t, ?_⟩
    calc
      (z ^ (n + 1)).re + (z ^ (n + 1)).im =
          ((z ^ n).re + (z ^ n).im) * (z.re + z.im) - 2 * (z ^ n).im * z.im := by
            rw [pow_succ]; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
      _ = _ := by rw [hk, ht, pow_succ]; ring

private theorem positive_linear_factor (a b : ℤ) (hp : Odd p) (hb : Even b)
    (hF : ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im = 1) :
    a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = 1 := by
  rcases unit_linear_factor a b p hp hF with hd | hd
  · exact hd
  · obtain ⟨k, hk⟩ := sum_mod_four (⟨a, b⟩ : GaussianInt) hb p
    change _ = (a + b) ^ p + 4 * k at hk
    rw [hF] at hk
    obtain ⟨t, ht⟩ := hb
    have hbase : (a + b) ≡ -1 [ZMOD 4] := by
      change (a + b) % 4 = (-1) % 4
      by_cases h : p % 4 = 1 <;> simp [h] at hd <;> omega
    have hres := hbase.pow p
    rw [hp.neg_one_pow] at hres
    change (a + b) ^ p % 4 = (-1) % 4 at hres
    omega

private theorem swap_coords (z : GaussianInt) (p : ℕ) (hp : Odd p) :
    ∃ w : GaussianInt, (w.im = z.re ∨ w.im = -z.re) ∧
      (w ^ p).re = (z ^ p).im ∧ (w ^ p).im = (z ^ p).re := by
  let I : GaussianInt := ⟨0, 1⟩
  have hi : I ^ 4 = 1 := by norm_num [I, pow_succ, Zsqrtd.ext_iff]
  have hi' : (-I) ^ 4 = 1 := by norm_num [I, pow_succ, Zsqrtd.ext_iff]
  have exchange (q : GaussianInt) : (I * star q).re = q.im ∧ (I * star q).im = q.re := by
    simp [I]
  obtain ⟨m, hm⟩ := hp
  by_cases h : p % 4 = 1
  · have hk : p = 4 * (p / 4) + 1 := by omega
    have hpI : I ^ p = I := by conv_lhs => rw [hk, pow_add, pow_mul, hi, one_pow, one_mul, pow_one]
    refine ⟨I * star z, Or.inl (by simp [I]), ?_⟩
    rw [mul_pow, hpI, ← star_pow]
    exact exchange (z ^ p)
  · have hk : p = 4 * (p / 4) + 3 := by omega
    have hpI : (-I) ^ p = I := by
      rw [hk, pow_add, pow_mul, hi', one_pow, one_mul]
      norm_num [I, pow_succ, Zsqrtd.ext_iff]
    refine ⟨(-I) * star z, Or.inr (by simp [I]), ?_⟩
    rw [mul_pow, hpI, ← star_pow]
    exact exchange (z ^ p)

/-- Normalize a Gaussian power representing x+i, allowing the signed exchange of its coordinates. -/
theorem normalize_extracted {x p : ℕ} (hp : Odd p) (z : GaussianInt) (u : GaussianIntˣ)
    (h : (⟨(x : ℤ), 1⟩ : GaussianInt) =
      (⟨1, 1⟩ : GaussianInt) * ((u : GaussianInt) * z ^ p)) :
    ∃ a b : ℤ, Even b ∧
      a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = 1 ∧
      ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im = 1 ∧
      (((⟨a, b⟩ : GaussianInt) ^ p).re - ((⟨a, b⟩ : GaussianInt) ^ p).im = x ∨
       ((⟨a, b⟩ : GaussianInt) ^ p).re - ((⟨a, b⟩ : GaussianInt) ^ p).im = -(x : ℤ)) := by
  obtain ⟨v, hv⟩ := absorb_gaussian_unit u z hp
  rw [hv] at h
  have hr := congrArg Zsqrtd.re h
  have hi := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, one_mul, mul_one] at hr hi
  have hsum : (v ^ p).re + (v ^ p).im = 1 := by linarith
  have hsub : (v ^ p).re - (v ^ p).im = x := by linarith
  by_cases he : Even v.im
  · obtain ⟨a, b⟩ := v
    exact ⟨a, b, he, positive_linear_factor a b hp he hsum, hsum, Or.inl hsub⟩
  · have hodd : v.re + (if p % 4 = 1 then (1 : ℤ) else -1) * v.im = 1 ∨
          v.re + (if p % 4 = 1 then (1 : ℤ) else -1) * v.im = -1 :=
      unit_linear_factor v.re v.im p hp hsum
    have hre : Even v.re := by
      simp only [Int.even_iff] at he ⊢
      by_cases hmod : p % 4 = 1 <;> simp [hmod] at hodd <;> omega
    obtain ⟨⟨a, b⟩, hb, hfirst, hsecond⟩ := swap_coords v p hp
    have hbe : Even b := by
      change b = v.re ∨ b = -v.re at hb
      rcases hb with hb | hb
      · rw [hb]; exact hre
      · rw [hb]; exact hre.neg
    have hF : ((⟨a, b⟩ : GaussianInt) ^ p).re + ((⟨a, b⟩ : GaussianInt) ^ p).im = 1 := by
      rw [hfirst, hsecond, add_comm]; exact hsum
    refine ⟨a, b, hbe, positive_linear_factor a b hp hbe hF, hF, Or.inr ?_⟩
    rw [hfirst, hsecond]
    linarith

end Stormer

#print axioms Stormer.normalize_extracted
