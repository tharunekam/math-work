import Mathlib

namespace Erdos552

private theorem square_mod_four (x : ℤ) :
    (x*x)%4 = 0 ∨ (x*x)%4 = 1 := by
  rw [Int.mul_emod]
  have h : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases h with h | h | h | h <;> norm_num [h]

/-- A simple rational signed eigenspace of a connected bipartite
regular leave would force this impossible congruence at order 0 mod 4. -/
theorem bipartite_leave_order_residue (N d s : ℤ)
    (hN : N = (d-1)*(d-1)+s*s+1) : N%4 ≠ 0 := by
  have hd := square_mod_four (d-1)
  have hs := square_mod_four s
  omega

/-- The two small-defect assumptions imply that the nonprincipal
top eigenvalue is separated from the rest. -/
theorem leave_cut_gap (R N e B : ℝ)
    (hR : 0 < R) (hN : 0 < N) (hB : 0 ≤ B)
    (hB2 : B*B ≤ 2*e) (he1 : 128*e < R*R)
    (he2 : 16*e ≤ N*R) :
    R/2 ≤ R-2*B-4*e/N := by
  have hb : 8*B ≤ R := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < 8*B+R by linarith)
    nlinarith only [hp, hB2, he1]
  have hd : 4*e/N ≤ R/4 := by
    apply (div_le_iff₀ hN).2
    linarith only [he2]
  linarith

/-- The small final energy threshold implies both supplementary
defect thresholds used for spectral separation and root displacement. -/
theorem leave_cut_thresholds (N R L e eta S : ℝ)
    (hN : 0 < N) (hR : 0 < R) (hL : 1 ≤ L) (hRL : R ≤ L)
    (he : 0 ≤ e) (heta : 0 < eta) (heta1 : eta ≤ 1)
    (hS : 1 ≤ S) (h : 128*L*e < eta*eta*N*R) :
    16*e ≤ N*R ∧ 8*e ≤ eta*N*S := by
  have hL0 : 0 < L := by linarith
  have hsq : eta*eta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left heta1 heta.le
    nlinarith only [hh, heta1]
  have h1 := mul_le_mul_of_nonneg_right hsq
    (show 0 ≤ N*R by positivity)
  have h2 := mul_le_mul_of_nonneg_right hL (show 0 ≤ 128*e by positivity)
  constructor
  · nlinarith only [h, h1, h2, he]
  · have h3 := mul_le_mul_of_nonneg_left hRL (show 0 ≤ eta*eta*N by positivity)
    have h4 : 128*e < eta*eta*N := by
      apply (mul_lt_mul_right₀ hL0).mp
      nlinarith only [h, h3]
    have h5 : eta*eta ≤ eta := by
      have hh := mul_le_mul_of_nonneg_left heta1 heta.le
      nlinarith only [hh]
    have h6 := mul_le_mul_of_nonneg_right h5 hN.le
    have h7 := mul_le_mul_of_nonneg_left hS (show 0 ≤ eta*N by positivity)
    nlinarith only [h4, h6, h7, he]

/-- Integer coordinate distance, eigenspace separation, and the
spectral residual together force a linear cut-defect lower bound. -/
theorem leave_cut_residual_budget (N R L e eta G D : ℝ)
    (hN : 0 < N) (hR : 0 < R) (heta : 0 < eta)
    (hG : R/2 ≤ G) (hD : D ≤ eta/2)
    (hres : N*(eta-D)^2*G ≤ 16*L*e) :
    eta*eta*N*R ≤ 128*L*e := by
  have hG0 : 0 ≤ G := by linarith
  have h1 : eta^2/4 ≤ (eta-D)^2 := by
    have hp := mul_nonneg
      (show 0 ≤ eta-D-eta/2 by linarith)
      (show 0 ≤ eta-D+eta/2 by linarith)
    nlinarith only [hp]
  have h2 := mul_le_mul_of_nonneg_left h1 hN.le
  have h3 := mul_le_mul_of_nonneg_right h2 hG0
  have h4 := mul_le_mul_of_nonneg_left hG
    (show 0 ≤ N*(eta^2/4) by positivity)
  nlinarith only [h3,h4,hres]

/-- Balancing a cut of a regular graph costs at most its original
monochromatic edge count. -/
theorem leave_cut_balance_cost (r p m ep em f c e' : ℤ)
    (h : r*(p-m) = 2*(ep-em)) (hf : 2*f = p-m)
    (hem : 0 ≤ em) (hc : c ≤ r*f) (he : e' ≤ ep+em+c) :
    e' ≤ 2*(ep+em) := by
  have hrf : r*f = ep-em := by
    rw [← hf] at h
    nlinarith only [h]
  linarith

/-- The linear near-square order family has a positive spectral
margin and controlled root size, uniformly over bounded offsets. -/
theorem leave_cut_midband_margin (m N d j R L K : ℤ)
    (hm : 0 ≤ m) (hj : 0 ≤ j) (hK : j ≤ K)
    (hN : 2*N = 2*m*m+m) (hd : d = m-j)
    (hR : R = N-d*d) (hL : L = N-1-(d-1)*(d-1))
    (hd0 : 0 ≤ d) :
    m ≤ 2*R ∧ 2*L ≤ (4*K+5)*m := by
  have hjd : 0 ≤ j*(m+d) := by positivity
  have hjm := mul_le_mul_of_nonneg_right hK hm
  rw [hd] at hR hL hjd
  constructor
  · nlinarith only [hN, hR, hjd]
  · nlinarith only [hN, hL, hjm, sq_nonneg (j+1)]

end Erdos552

#print axioms Erdos552.bipartite_leave_order_residue
#print axioms Erdos552.leave_cut_gap
#print axioms Erdos552.leave_cut_thresholds
#print axioms Erdos552.leave_cut_residual_budget
#print axioms Erdos552.leave_cut_balance_cost
#print axioms Erdos552.leave_cut_midband_margin
