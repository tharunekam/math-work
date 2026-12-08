import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace E1052.SiblingFixedRoot

/-- The successor of a fixed-layer prime containing one symbolic low prime falls
strictly between two consecutive powers after scaling by its known marks. -/
theorem supplier_bounds (j u r : ℤ) (e : ℕ)
    (hj : 2 ≤ j) (hu : 1 ≤ u) (hr : 2 ≤ r) :
    2*j*u*(r-1)^(e+1) < 2*u*(j*r-1)*r^e-1 ∧
      2*u*(j*r-1)*r^e-1 < 2*j*u*r^(e+1) := by
  have he : 1 ≤ r^e := one_le_pow₀ (by omega)
  have hle : (r-1)^e ≤ r^e := pow_le_pow_left₀ (by omega) (by omega) e
  have hs := mul_le_mul_of_nonneg_right hu (show 0 ≤ j - 1 by omega)
  have ho : (1 : ℤ) ≤ u*(j-1) := by nlinarith only [hs, hj]
  have ht := mul_le_mul_of_nonneg_right ho (show 0 ≤ r^e by omega)
  have hgap : 1 < 2*u*(j-1)*r^e := by nlinarith only [ht, he]
  constructor
  · calc
      2*j*u*(r-1)^(e+1) ≤ 2*j*u*(r^e*(r-1)) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by omega)) (by positivity)
      _ < 2*u*(j*r-1)*r^e-1 := by nlinarith only [hgap]
  · rw [pow_succ]
    have hprod : 0 ≤ u*r^e := mul_nonneg (by omega) (by omega)
    nlinarith only [hprod]

/-- Allocation of the known factors cancels in the product. -/
theorem pair_bounds (j m u v r : ℤ) (e f : ℕ)
    (hj : 2 ≤ j) (hm : 2 ≤ m) (hu : 1 ≤ u) (hv : 1 ≤ v) (hr : 2 ≤ r) :
    let p := 2*u*(j*r-1)*r^e-1
    let q := 2*v*(m*r-1)*r^f-1
    4*j*m*(u*v)*(r-1)^(e+f+2) < p*q ∧ p*q < 4*j*m*(u*v)*r^(e+f+2) := by
  dsimp only
  have A := supplier_bounds j u r e hj hu hr
  have B := supplier_bounds m v r f hm hv hr
  have ra : 0 < r-1 := by omega
  have ha : 0 < 2*j*u*(r-1)^(e+1) := by positivity
  have hb : 0 < 2*m*v*(r-1)^(f+1) := by positivity
  have h1 := mul_lt_mul_of_pos_right A.1 hb
  have h2 := mul_lt_mul_of_pos_left B.1 (lt_trans ha A.1)
  have h3 := mul_lt_mul_of_pos_right A.2 (lt_trans hb B.1)
  have h4 := mul_lt_mul_of_pos_left B.2 (lt_trans (lt_trans ha A.1) A.2)
  have en : e+f+2 = (e+1)+(f+1) := by omega
  have rearrange (x : ℤ) : 4*j*m*(u*v)*x^(e+f+2) =
      (2*j*u*x^(e+1))*(2*m*v*x^(f+1)) := by
    rw [en, pow_add x (e+1) (f+1)]
    ring
  rw [rearrange (r-1), rearrange r]
  exact ⟨lt_trans h1 h2, lt_trans h3 h4⟩

end E1052.SiblingFixedRoot
