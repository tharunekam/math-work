import Mathlib

/-! Boundary-flux identities for oppositely oriented matching deficits. -/

open Finset

namespace W34BoundaryCusp

theorem weighted_flux {ι : Type*} (events : Finset ι)
    (w a b u v : ι → ℝ) {s d B mean : ℝ}
    (shift : ∀ i ∈ events, (a i + b i) - (u i + v i) = s)
    (mass : ∑ i ∈ events, w i = 1-d)
    (positive : ∑ i ∈ events, w i*(a i+b i) = 2*(mean-B))
    (negative : ∑ i ∈ events, w i*(u i+v i) = 2*(mean-(d-B))) :
    s*(1-d) = 2*(d-2*B) := by
  have h : s*(1-d) =
      (∑ i ∈ events, w i*(a i+b i)) - (∑ i ∈ events, w i*(u i+v i)) := by
    calc
      s*(1-d) = (∑ i ∈ events, w i)*s := by rw [mass]; ring
      _ = ∑ i ∈ events, w i*s := Finset.sum_mul _ _ _
      _ = ∑ i ∈ events, w i*((a i+b i)-(u i+v i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [shift i hi]
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib]
  rw [positive, negative] at h
  linarith

theorem boundary_fraction {s d B : ℝ} (hs : 0 < s) (ht : s < 2/3)
    (hB : 0 ≤ B) (hBs : B ≤ s*d) (flux : s*(1-d) = 2*(d-2*B)) :
    s/(2+s) ≤ d ∧ d ≤ s/(2-3*s) := by
  constructor
  · apply (div_le_iff₀ (by linarith : 0 < 2+s)).2
    nlinarith only [flux,hB]
  · apply (le_div_iff₀ (by linarith : 0 < 2-3*s)).2
    nlinarith only [flux,hBs]

theorem quadratic_error {s d B : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/3)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hBs : B ≤ s*d) (flux : s*(1-d) = 2*(d-2*B)) :
    |d-s/2| ≤ 3*s^2/2 := by
  have hprod : 0 ≤ d*(1-3*s) := mul_nonneg hd (by linarith)
  have hds : d ≤ s := by nlinarith only [flux,hBs,hprod]
  have hmul := mul_le_mul_of_nonneg_left hds hs
  rw [abs_le]
  constructor <;> nlinarith only [flux,hB,hBs,hmul,sq_nonneg s]

theorem boundary_ratio {s d B : ℝ} (hs : 0 < s) (ht : s ≤ 1/3)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hBs : B ≤ s*d) (flux : s*(1-d) = 2*(d-2*B)) :
    |d/s-1/2| ≤ 3*s/2 := by
  have he : d/s-1/2 = (d-s/2)/s := by field_simp; ring
  rw [he, abs_div, abs_of_pos hs]
  apply (div_le_iff₀ hs).2
  nlinarith only [quadratic_error hs.le ht hd hB hBs flux]

end W34BoundaryCusp
