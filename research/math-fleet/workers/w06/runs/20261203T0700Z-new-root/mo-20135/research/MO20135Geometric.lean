import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_20135

open scoped BigOperators

theorem sum_quarter_Icc_le (M : ℕ) :
    (∑ s ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ s) ≤ 1 / 3 := by
  have hcover : insert 0 (Finset.Icc 1 M) ⊆ Finset.range (M + 1) := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · simp
    · exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hs).2; omega)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hcover
    (fun (s : ℕ) _ _ => pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) s)
  have h0 : 0 ∉ Finset.Icc 1 M := by simp
  rw [Finset.sum_insert h0, pow_zero] at hsum
  have hgeom := geom_sum_mul_neg (1 / 4 : ℝ) (M + 1)
  have hpos := pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) (M + 1)
  linarith

/-- If the sizes of the bad layers are bounded by a quarter-geometric series
times the whole family, at least half the family remains. -/
theorem card_le_twice_good_of_geometric {α : Type*} [DecidableEq α]
    (Ω bad : Finset α) (M : ℕ) (a : ℕ → ℕ) (hsub : bad ⊆ Ω)
    (hbad : bad.card ≤ ∑ s ∈ Finset.Icc 1 M, a s)
    (hterm : ∀ s ∈ Finset.Icc 1 M,
      (a s : ℝ) ≤ (1 / 4 : ℝ) ^ s * Ω.card) :
    Ω.card ≤ 2 * (Ω \ bad).card := by
  have hreal : (bad.card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 M, (a s : ℝ) := by
    exact_mod_cast hbad
  have hbound : (bad.card : ℝ) ≤ (1 / 3 : ℝ) * Ω.card := by
    calc
      _ ≤ ∑ s ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ s * Ω.card :=
        hreal.trans (Finset.sum_le_sum hterm)
      _ = (∑ s ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ s) * Ω.card := by
        rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_quarter_Icc_le M) (Nat.cast_nonneg _)
  have htwice : 2 * bad.card ≤ Ω.card := by
    have hb : 0 ≤ (bad.card : ℝ) := Nat.cast_nonneg _
    have h : 2 * (bad.card : ℝ) ≤ Ω.card := by linarith
    exact_mod_cast h
  rw [Finset.card_sdiff_of_subset hsub]
  omega

end OMA.S_mo_20135
