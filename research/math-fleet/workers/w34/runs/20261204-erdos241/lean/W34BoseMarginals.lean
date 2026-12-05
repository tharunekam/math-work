import Mathlib

/-! # A finite certificate from the marginals of the two ordered triples -/

namespace W34BoseMarginals

def w (i : Fin 4) : ℤ := ![8, -3, 2, 0] i

def v (i : Fin 4) : ℤ := ![-5, 1, -1, 0] i

theorem cell (i j : Fin 4) :
    w i + w j + (j.val : ℤ) * v i + (i.val : ℤ) * v j ≤
      if i = 0 ∧ j = 0 then 16 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

noncomputable def cut (p : ℝ) : ℝ := 33*p^3 - 37*p^2 + 15*p - 3

theorem binomial_identity (p : ℝ) :
    2 * ((8 - 15*(1-p))*p^3 + (-3 + 3*(1-p))*3*(1-p)*p^2 +
      (2 - 3*(1-p))*3*(1-p)^2*p) = 2*p*cut p := by
  unfold cut
  ring

theorem increasing : StrictMono cut := by
  intro a b hab
  have hn : 0 ≤ (a-b)^2 := sq_nonneg _
  have hs : 0 ≤ (99*(a+b)-74)^2 := sq_nonneg _
  have hf : 0 < 33*(b^2+b*a+a^2)-37*(b+a)+15 := by
    nlinarith only [hn,hs]
  have h := mul_pos (sub_pos.mpr hab) hf
  unfold cut
  nlinarith only [h]

theorem upper_of_certificate {p : ℝ} (h : p * cut p ≤ 0) :
    p < 0.627868 := by
  by_contra! hl
  have hpos : 0 < p := by linarith
  have hc : 0 < cut 0.627868 := by norm_num [cut]
  exact (not_lt_of_ge h) (mul_pos hpos (hc.trans_le (increasing.monotone hl)))

theorem unique_cutoff :
    ∃! p : ℝ, cut p = 0 := by
  have hcont : Continuous cut := by unfold cut; fun_prop
  have hzero : cut 0 ≤ 0 := by norm_num [cut]
  have hone : 0 ≤ cut 1 := by norm_num [cut]
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1)
    (by norm_num) hcont.continuousOn ⟨hzero,hone⟩
  exact ⟨r, hr, fun y hy => increasing.injective (hy.trans hr.symm)⟩

end W34BoseMarginals
