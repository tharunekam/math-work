import Mathlib

open Metric
open scoped Classical
namespace W57.NearUnitQuantization

/-- The exact endpoint at which a circle of radius 1+8/D ceases to include the
first admissible nonunit squared distance, 1+1/q. -/
theorem below_first_level {q : ℕ} {D : ℝ} (hq : 0 < q)
    (hD : 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < D) :
    (q:ℝ)*(1+8/D)^2 < (q:ℝ)+1 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hd : 0 < D := lt_trans (by positivity) hD
  have hroot := Real.sq_sqrt (show (0:ℝ) ≤ (q:ℝ)^2+q by positivity)
  have hlow : 8*Real.sqrt ((q:ℝ)^2+q) < D-8*q := by linarith only [hD]
  have hs := (sq_lt_sq₀ (by positivity) (le_trans (by positivity) hlow.le)).mpr hlow
  have hpoly : 16*(q:ℝ)*D+64*q < D^2 := by nlinarith only [hs,hroot]
  have he : ((q:ℝ)*(1+8/D)^2)*D^2=(q:ℝ)*(D+8)^2 := by
    field_simp <;> ring
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_right hn (sq_nonneg D)
  rw [he] at hh
  nlinarith only [hh,hpoly]

/-- Unit separation and integer numerator over q force a short side to be exactly one. -/
theorem short_side_eq_one {q : ℕ} {D s : ℝ} (hq : 0 < q)
    (hD : 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < D)
    (hs : 1 ≤ s) (hshort : s ≤ 1+8/D) (hnum : ∃ k : ℤ, (q:ℝ)*s^2=(k:ℝ)) : s=1 := by
  obtain ⟨k,hk⟩ := hnum
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have h₁ : (1:ℝ) ≤ s^2 := by nlinarith only [hs,sq_nonneg (s-1)]
  have hlo : (q:ℝ) ≤ (k:ℝ) := by
    rw [←hk]; simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ hp.le
  have hspos : 0 ≤ s := zero_le_one.trans hs
  have hi := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hspos (hspos.trans hshort)).mpr hshort) hp.le
  have hhi : (k:ℝ) < (q:ℝ)+1 := hk.symm.trans_lt (hi.trans_lt (below_first_level hq hD))
  have hlo' : (q:ℤ) ≤ k := by exact_mod_cast hlo
  have hhi' : k < (q:ℤ)+1 := by exact_mod_cast hhi
  have he : k=(q:ℤ) := by omega
  have hreal : (k:ℝ)=(q:ℝ) := by exact_mod_cast he
  have hh : s^2=1 := by
    apply mul_left_cancel₀ hp.ne'
    simpa only [mul_one] using hk.trans hreal
  nlinarith only [hh,hs]

/-- All three metric sides satisfy the exact conclusion, with no assumptions on
unrelated distances or the dimension of the metric space. -/
theorem exact_triangle {X : Type*} [PseudoMetricSpace X] {a b c : X} {q : ℕ} {D : ℝ}
    (hq : 0 < q) (hD : 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < D)
    (ab : 1 ≤ dist a b ∧ dist a b ≤ 1+8/D ∧ ∃ k : ℤ, (q:ℝ)*(dist a b)^2=(k:ℝ))
    (ac : 1 ≤ dist a c ∧ dist a c ≤ 1+8/D ∧ ∃ k : ℤ, (q:ℝ)*(dist a c)^2=(k:ℝ))
    (bc : 1 ≤ dist b c ∧ dist b c ≤ 1+8/D ∧ ∃ k : ℤ, (q:ℝ)*(dist b c)^2=(k:ℝ)) :
    dist a b=1 ∧ dist b c=1 ∧ dist a c=1 :=
  ⟨short_side_eq_one hq hD ab.1 ab.2.1 ab.2.2,
   short_side_eq_one hq hD bc.1 bc.2.1 bc.2.2,
   short_side_eq_one hq hD ac.1 ac.2.1 ac.2.2⟩

#print axioms exact_triangle

end W57.NearUnitQuantization
