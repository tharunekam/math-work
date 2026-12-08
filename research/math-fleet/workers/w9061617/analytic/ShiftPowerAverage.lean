import Mathlib

/-! Power weights in the averaged A-process, with the constant uniform in H. -/

namespace Fleet687.ClassicalPairs
open Finset Set

theorem sum_shift_power (H : ℕ) {p : ℝ} (hp : 0<p) (hp1 : p ≤ 1) :
    ∑ h ∈ Ico 1 H, (h:ℝ)^(p-1) ≤ (H:ℝ)^p/p := by
  have step (n : ℕ) :
      ((n:ℝ)+1)^(p-1) ≤ (((n:ℝ)+1)^p-(n:ℝ)^p)/p := by
    obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x^p)
      (fun x ↦ p*x^(p-1)) (show (n:ℝ)<n+1 by linarith)
      (Real.continuous_rpow_const hp.le).continuousOn (fun x hx ↦
        Real.hasDerivAt_rpow_const (Or.inl ((Nat.cast_nonneg n).trans_lt hx.1).ne'))
    rw [show (n:ℝ)+1-n=1 by ring,div_one] at eq
    have mono := Real.rpow_le_rpow_of_nonpos ((Nat.cast_nonneg n).trans_lt hy.1) hy.2.le
      (show p-1 ≤ 0 by linarith)
    apply (le_div_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_left mono hp.le]
  have running (N : ℕ) : ∑ k ∈ range N, ((1+k:ℕ):ℝ)^(p-1) ≤ (N:ℝ)^p/p := by
    induction N with
    | zero => simp [Real.zero_rpow hp.ne']
    | succ n ih =>
      rw [sum_range_succ]
      calc
        _ ≤ (n:ℝ)^p/p + (((n:ℝ)+1)^p-(n:ℝ)^p)/p :=
          add_le_add ih (by simpa [add_comm] using step n)
        _ = _ := by push_cast; ring
  rw [sum_Ico_eq_sum_range]
  exact (running (H-1)).trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le H 1) hp.le) hp.le)

theorem sum_inverse_sqrt (H : ℕ) :
    ∑ h ∈ Ico 1 H, (h:ℝ)^(-(1:ℝ)/2) ≤ 2*Real.sqrt H := by
  have bound := sum_shift_power H (p:=(1:ℝ)/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ)/2-1= -1/2 by norm_num, ← Real.sqrt_eq_rpow] at bound
  linarith

theorem sum_inverse_fourth_root (H : ℕ) :
    ∑ h ∈ Ico 1 H, (h:ℝ)^(-(1:ℝ)/4) ≤ (4/3:ℝ)*(H:ℝ)^((3:ℝ)/4) := by
  have bound := sum_shift_power H (p:=(3:ℝ)/4) (by norm_num) (by norm_num)
  rw [show (3:ℝ)/4-1= -1/4 by norm_num] at bound
  linarith

#print axioms sum_shift_power
end Fleet687.ClassicalPairs
