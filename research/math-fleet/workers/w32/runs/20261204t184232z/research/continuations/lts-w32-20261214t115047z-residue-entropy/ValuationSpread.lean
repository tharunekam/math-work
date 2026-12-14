import Mathlib

namespace W32ValuationSpread

theorem secant_identity {R : Type*} [CommRing R]
    (z w zc wc L : R) (hz : z*zc=L) (hw : w*wc=L) :
    ((z-w)*(zc-wc))*z*w = -L*(z-w)^2 := by
  have h : (zc-wc)*z*w = L*w-L*z := by
    calc
      (zc-wc)*z*w = (z*zc)*w-(w*wc)*z := by ring
      _ = L*w-L*z := by rw [hz, hw]
  calc
    ((z-w)*(zc-wc))*z*w = (z-w)*((zc-wc)*z*w) := by ring
    _ = -L*(z-w)^2 := by rw [h]; ring

theorem spread_unequal (s e f : ℤ) :
    s-e-f+2*min e f = s-|e-f| := by
  rcases le_total e f with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem cut_capacity (k h : ℤ) : 4*(h*(k-h)) ≤ k^2 := by
  nlinarith [sq_nonneg (k-2*h)]

theorem cancel_certificate (D I B T : ℝ) (C f g : ℕ)
    (hI : 0 < I) (hB : 0 < B) (hc : C=f+g)
    (h : D*I^C*B^f ≤ T*(I*B)^C) :
    D ≤ T*B^g := by
  have hp : B^C=B^f*B^g := by rw [hc, pow_add]
  have hh : D*(I^C*B^f) ≤ (T*B^g)*(I^C*B^f) := by
    calc
      D*(I^C*B^f) = D*I^C*B^f := by ring
      _ ≤ T*(I*B)^C := h
      _ = (T*B^g)*(I^C*B^f) := by rw [mul_pow, hp]; ring
  by_contra! hn
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hn (by positivity))

theorem mass_cap (k S B q ell : ℝ)
    (hk : 0 ≤ k) (hS : 0 < S) (hq : 0 < q)
    (hm : q*B ≤ S) (he : ell ≤ S)
    (hBudget : k*(2*S-q*B) ≤ 4*q*(S+ell)) :
    k ≤ 8*q := by
  by_contra! hbad
  have h₁ : 0 ≤ k*(S-q*B) := mul_nonneg hk (sub_nonneg.mpr hm)
  have h₂ : 0 ≤ 4*q*(S-ell) := mul_nonneg (by positivity) (sub_nonneg.mpr he)
  have h₃ : 0 < (k-8*q)*S := mul_pos (sub_pos.mpr hbad) hS
  nlinarith only [hBudget, h₁, h₂, h₃]

def A : Finset (ℤ × ℤ) := {(-10,-2),(-2,8),(-2,4),(8,7),(10,2)}
def B : Finset (ℤ × ℤ) := {(-15,-7),(11,6),(15,7),(-14,-3),(-11,-6)}
def sq (a b : ℤ × ℤ) : ℤ :=
    (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exact_palette :
    A.card=5 ∧ B.card=5 ∧ Disjoint A B ∧
    labels={13,25,49,91,109,133,147,151,199,247,283,307,337,364,403,481} := by decide

def local13 : Finset (ℕ × ℕ) :=
    ((Finset.range 13).product (Finset.range 13)).filter fun z =>
      ((z.1 ∈ ({1,3,4,9,10,12} : Finset ℕ)) ↔
        z.2 ∉ ({1,3,4,9,10,12} : Finset ℕ)) ∧
      (23-z.1)*(24-z.2)%13=12

set_option maxRecDepth 10000 in
theorem local13_exact : local13 = {(2,3),(3,0),(11,10)} := by decide

theorem actual_fiber :
    (B.filter fun b => sq (-10,-2) b = 25).card = 1 := by decide

theorem strict_certificate :
    (13^4 : ℕ) > 5^5 ∧ 13^4 ≤ 5^5*25^10 := by decide

end W32ValuationSpread
