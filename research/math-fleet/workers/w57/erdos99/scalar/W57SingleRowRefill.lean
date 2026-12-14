import Mathlib

namespace W57.SingleRowRefill

theorem exceptional_row_balance (w s : ℝ) (hw : 0 < w) (hs : 0 ≤ s) :
    0 ≤ s / w ∧ w * (s / w) - s = 0 := by
  constructor
  · exact div_nonneg hs hw.le
  · field_simp [ne_of_gt hw]
    <;> ring

theorem one_extra_after_deletion (n s m : ℕ) (h : n + 1 ≤ s + m)
    (hs : 1 ≤ s) : n ≤ (s - 1) + m := by
  omega

theorem erosion_charge (rho a p0 ph pc i0 i1 m mc δ : ℝ)
    (hcount : m = rho*a-p0/2+1-δ)
    (hdeep : mc ≤ rho*(a-i0-i1)+pc/2+1)
    (htrap : (p0+ph)/2 ≤ rho*i0) :
    rho*i1+(ph-pc)/2-δ ≤ m-mc := by
  linarith

theorem buffer_budget (rho eta pc i1 ph δ : ℝ)
    (hρ : 0 ≤ rho) (hint : eta*pc ≤ i1)
    (hmono : pc ≤ ph) (h : rho*i1+(ph-pc)/2 ≤ δ) :
    rho*eta*pc ≤ δ := by
  have hm := mul_le_mul_of_nonneg_left hint hρ
  linarith

theorem weighted_clearance (rho eta pc pi x δ : ℝ)
    (hρ : 0 ≤ rho) (he : 0 ≤ eta)
    (hp : pi*(x-1) ≤ pc) (h : rho*eta*pc ≤ δ) :
    rho*eta*pi*(x-1) ≤ δ := by
  have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg hρ he)
  calc
    rho*eta*pi*(x-1) = (rho*eta)*(pi*(x-1)) := by ring
    _ ≤ rho*eta*pc := hm
    _ ≤ δ := h

end W57.SingleRowRefill
