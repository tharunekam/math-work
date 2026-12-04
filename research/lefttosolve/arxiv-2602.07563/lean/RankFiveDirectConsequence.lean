import RankFiveDirectBindingCore

noncomputable section

namespace WastlundRankFiveDirectDisk

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic
open WastlundRankFiveBoxTransfer WastlundRankFiveBoxRecurrence

/-- The fixed coefficient-tensor assertion used in the recurrence implication. -/
abbrev VerifiedTensor : Prop := ∀ {m n : ℝ}, 5 ≤ m → 5 ≤ n → ∀ u : ℂ, ‖u‖ ≤ (26/25 : ℝ) →
  pair (lookup raw : Source) (fun i => ((m-5 : ℝ) : ℂ)^i.val)
    (fun j => ((n-5 : ℝ) : ℂ)^j.val) (fun k => u^k.val) ≠ 0

/-- The homogeneous numerator obtained directly from all twenty original
rank-five equations is nonzero throughout the enlarged closed disk. -/
theorem forward_of_identity (identity : ∀ x y t : ℂ, WastlundRankFiveDirect.difference x y t = 0)
    (verified : VerifiedTensor) {m n : ℝ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (u : ℂ) (hu : ‖u‖ ≤ (26/25 : ℝ)) :
    forwardNumerator m n ((m:ℂ)*n*u/5) ≠ 0 := by
  have hx : (((m-5 : ℝ) : ℂ) + 5) = m := by push_cast; ring
  have hy : (((n-5 : ℝ) : ℂ) + 5) = n := by push_cast; ring
  have hf := WastlundRankFiveDirect.forward_table_of_identity identity ((m-5 : ℝ) : ℂ) ((n-5 : ℝ) : ℂ) u
  rw [hx,hy] at hf
  have hmz : (m : ℂ) ≠ 0 := by exact_mod_cast (by linarith : m ≠ 0)
  have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast (by linarith : n ≠ 0)
  have hp : horizon (n : ℂ) ≠ 0 := by
    unfold horizon
    repeat' apply mul_ne_zero
    all_goals norm_cast <;> linarith
  have ht : pair (lookup raw : Source) (fun i => ((m-5 : ℝ) : ℂ)^i.val)
      (fun j => ((n-5 : ℝ) : ℂ)^j.val) (fun k => u^k.val) ≠ 0 :=
    verified hm hn u hu
  intro hzero
  rw [hzero, mul_zero] at hf
  exact (mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ (mul_ne_zero hmz hnz))) ht) hf.symm

/-- The same bound in the original spectral coordinate of the equations. -/
theorem spectral_of_identity (identity : ∀ x y t : ℂ, WastlundRankFiveDirect.difference x y t = 0)
    (verified : VerifiedTensor) {m n : ℝ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (z : ℂ) (hz : ‖z‖ ≤ (26/125 : ℝ)*m*n) : forwardNumerator m n z ≠ 0 := by
  let u : ℂ := 5*z/((m:ℂ)*n)
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hmn : 0 < m*n := mul_pos hm0 hn0
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hu : ‖u‖ ≤ (26/25 : ℝ) := by
    have he : ‖u‖ = 5*‖z‖/(m*n) := by
      norm_num [u, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hm0, abs_of_pos hn0]
    rw [he, div_le_iff₀ hmn]
    nlinarith
  have hcalc : (m:ℂ)*n*u/5 = z := by
    have he : u*((m:ℂ)*n) = 5*z := (eq_div_iff (mul_ne_zero hmc hnc)).mp rfl
    linear_combination (1/5 : ℂ) * he
  exact hcalc ▸ forward_of_identity identity verified hm hn u hu

end WastlundRankFiveDirectDisk
