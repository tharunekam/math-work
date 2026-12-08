import ReducedFormBox
import Mathlib.NumberTheory.Zsqrtd.Basic

namespace Mordell82

private abbrev Quad := Zsqrtd (82 : ℤ)

private theorem shrink_inequalities (h k : ℤ)
    (hn : |h^2-82*k^2| ≤ 729) (hk : 7 ≤ |k|) :
    8*|k| < |h| ∧ |h| < 10*|k| := by
  have hab := abs_le.mp hn
  have hk2 : 49 ≤ |k|^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ |k|+7 by positivity)]
  constructor
  · by_contra! hh
    have hs := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 8*|k|+|h| by positivity)
    nlinarith [sq_abs h, sq_abs k]
  · by_contra! hh
    have hs := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ |h|+10*|k| by positivity)
    nlinarith [sq_abs h, sq_abs k]

private theorem choose_small_imag (E : Quad)
    (hn : |E.norm| ≤ 729) (hk : 7 ≤ |E.im|) :
    ∃ u : Quad, u.norm = -1 ∧ |(E*u).im| < |E.im| := by
  have h0 : |E.re^2-82*E.im^2| ≤ 729 := by
    simpa only [Zsqrtd.norm_def,pow_two,mul_assoc] using hn
  obtain ⟨hl,hh⟩ := shrink_inequalities _ _ h0 hk
  have cases' : |E.re+9*E.im| < |E.im| ∨ |-E.re+9*E.im| < |E.im| := by
    rcases le_total 0 E.re with ha | ha <;> rcases le_total 0 E.im with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb] at hl hh
      right
      rw [abs_lt, abs_of_nonneg hb]
      omega
    · rw [abs_of_nonneg ha, abs_of_nonpos hb] at hl hh
      left
      rw [abs_lt, abs_of_nonpos hb]
      omega
    · rw [abs_of_nonpos ha, abs_of_nonneg hb] at hl hh
      left
      rw [abs_lt, abs_of_nonneg hb]
      omega
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at hl hh
      right
      rw [abs_lt, abs_of_nonpos hb]
      omega
  rcases cases' with hp | hm
  · refine ⟨⟨9,1⟩, by decide, ?_⟩
    simpa [Zsqrtd.im_mul,mul_comm] using hp
  · refine ⟨⟨9,-1⟩, by decide, ?_⟩
    simpa [Zsqrtd.im_mul,mul_comm] using hm

private theorem small_real_bound (h k : ℤ)
    (hn : |h^2-82*k^2| ≤ 729) (hk : |k| ≤ 6) : |h| ≤ 61 := by
  have hb := abs_le.mp hn
  have hk2 : |k|^2 ≤ 36 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0≤6+|k| by positivity)]
  by_contra! hh
  have hh' : 62 ≤ |h| := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show 0≤|h|+62 by positivity), sq_abs h, sq_abs k]

private theorem norm_formula (E : Quad) :
    E.re^2-82*E.im^2 = E.norm := by rw [Zsqrtd.norm_def]; ring

private theorem box_coefficients (A b : ℤ) (E T : Quad)
    (he : E*(⟨b,1⟩ : Quad)^3=((A^3 : ℤ) : Quad)*T) :
    A^3 ∣ boxRe b E.re E.im ∧ A^3 ∣ boxIm b E.re E.im := by
  constructor
  · refine ⟨T.re, ?_⟩
    calc
      boxRe b E.re E.im = (E*(⟨b,1⟩ : Quad)^3).re := by
        simp [boxRe,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
      _ = A^3*T.re := by
        rw [he]
        simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]
  · refine ⟨T.im, ?_⟩
    calc
      boxIm b E.re E.im = (E*(⟨b,1⟩ : Quad)^3).im := by
        simp [boxIm,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
      _ = A^3*T.im := by
        rw [he]
        simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero]

/-- Descent by the norm-minus-one units 9 ± √82 reduces every admissible
leading coefficient to the finite reduced-form box. -/
theorem small_norm_leading_unit (A b : ℤ) (hA : A ≠ 0) (h9 : |A| ≤ 9)
    (hb : 2*|b| ≤ |A|) (hd : A ∣ b^2-82) (E T : Zsqrtd (82 : ℤ))
    (hn : |E.norm| = |A^3|)
    (he : E*(⟨b,1⟩ : Zsqrtd (82 : ℤ))^3=((A^3 : ℤ) : Zsqrtd (82 : ℤ))*T) :
    A=1 ∨ A= -1 := by
  have h729 : |A^3| ≤ 729 := by
    rw [abs_pow]
    calc
      |A|^3 ≤ (9 : ℤ)^3 := by gcongr
      _ = _ := by norm_num
  suffices aux : ∀ n : ℕ, ∀ E T : Quad, E.im.natAbs=n → |E.norm|=|A^3| →
      E*(⟨b,1⟩ : Quad)^3=((A^3 : ℤ) : Quad)*T → A=1 ∨ A= -1 by
    exact aux E.im.natAbs E T rfl hn he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E T hn' heq hprod
    by_cases hk : |E.im| ≤ 6
    · have heqn : |E.re^2-82*E.im^2| = |A^3| := by rw [norm_formula,heq]
      obtain ⟨hr,hi⟩ := box_coefficients A b E T hprod
      exact reduced_form_box A b E.re E.im hA h9 hb hd hk
        (small_real_bound _ _ (heqn.le.trans h729) hk) heqn hr hi
    · obtain ⟨u,hu,hum⟩ := choose_small_imag E (heq.le.trans h729) (by omega)
      have hm : (E*u).im.natAbs < n := by
        rw [← hn']
        have hcast : (((E*u).im.natAbs : ℕ):ℤ) < ((E.im.natAbs:ℕ):ℤ) := by
          simpa only [Int.natCast_natAbs] using hum
        exact_mod_cast hcast
      apply ih (E*u).im.natAbs hm (E*u) (T*u) rfl
      · rw [Zsqrtd.norm_mul,hu,mul_neg_one,abs_neg,heq]
      · calc
          E*u*(⟨b,1⟩ : Quad)^3 = (E*(⟨b,1⟩ : Quad)^3)*u := by ac_rfl
          _ = ((A^3 : ℤ) : Quad)*(T*u) := by rw [hprod,mul_assoc]

#print axioms small_norm_leading_unit

end Mordell82
