import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Erdos132.LacunaryTermBalance
open scoped BigOperators

/-- A nontrivial cancellation among six real terms has two distinct terms of
comparable absolute value. The factor five is best possible. -/
theorem two_balanced {f : Fin 6 → ℝ} (zero : ∑ i, f i = 0)
    (nonzero : ∃ i, f i ≠ 0) :
    ∃ a b, a ≠ b ∧ 0 < |f b| ∧ |f b| ≤ |f a| ∧ |f a| ≤ 5 * |f b| := by
  classical
  obtain ⟨i, hi⟩ := nonzero
  obtain ⟨a, ha, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun k : Fin 6 => |f k|) ⟨i, Finset.mem_univ i⟩
  let rest := (Finset.univ : Finset (Fin 6)).erase a
  have size : rest.card = 5 := by
    dsimp only [rest]
    rw [Finset.card_erase_of_mem ha]
    decide
  have occupied : rest.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb, hsecond⟩ := rest.exists_max_image (fun k => |f k|) occupied
  have nab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have largest : 0 < |f a| :=
    (abs_pos.mpr hi).trans_le (hmax i (Finset.mem_univ i))
  have cancel : (∑ k ∈ rest, f k) + f a = 0 :=
    (Finset.sum_erase_add Finset.univ f ha).trans zero
  have negsum : (∑ k ∈ rest, f k) = -f a := by linarith only [cancel]
  have upper := Finset.abs_sum_le_sum_abs f rest
  rw [negsum, abs_neg] at upper
  have small := rest.sum_le_card_nsmul (fun k => |f k|) |f b| hsecond
  rw [size] at small
  have comparable : |f a| ≤ 5 * |f b| := upper.trans (by simpa [nsmul_eq_mul] using small)
  exact ⟨a, b, nab, by linarith only [largest, comparable],
    hmax b (Finset.mem_univ b), comparable⟩

/-- A fixed pair of coefficients supplies at most three possible integer
exponent differences, even when either coefficient can be the larger term. -/
theorem exponent_window (T : Finset ℤ) (c r : ℝ) (hc : 0 < c) (hr : 0 < r)
    (band : ∀ j ∈ T, r ≤ 5 * (c * (4 : ℝ) ^ j) ∧ c * (4 : ℝ) ^ j ≤ 5*r) :
    T.card ≤ 3 := by
  classical
  by_cases empty : T.Nonempty
  · let a := T.min' empty
    have ha : a ∈ T := Finset.min'_mem T empty
    have contain : T ⊆ Finset.Icc a (a+2) := by
      intro j hj
      refine Finset.mem_Icc.mpr ⟨Finset.min'_le T j hj, ?_⟩
      by_contra! far
      have gap : a+3 ≤ j := by omega
      have step := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) gap
      rw [zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)] at step
      norm_num at step
      have scale := mul_le_mul_of_nonneg_left step hc.le
      have lower := (band a ha).1
      have upper := (band j hj).2
      linarith only [scale, lower, upper, hr]
    apply (Finset.card_le_card contain).trans
    rw [Int.card_Icc]
    omega
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [he]

end Erdos132.LacunaryTermBalance
#print axioms Erdos132.LacunaryTermBalance.two_balanced
#print axioms Erdos132.LacunaryTermBalance.exponent_window
