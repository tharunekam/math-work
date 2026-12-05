import DigitBlocks
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Ring

namespace OMA.A093811Tail
open Finset

def weight (x : ℕ) : ℕ := (Nat.digits 10 x).prod

/-- The decimal prefix estimate also used by @ordinarybob in A093811, note 755555. -/
theorem prefix_weight (tail value : ℕ) : weight value ≤ 9^tail * weight (value / 10^tail) := by
  induction tail generalizing value with
  | zero => simp
  | succ tail ih =>
    have one : weight value ≤ 9 * weight (value/10) := by
      cases value with
      | zero => decide
      | succ value =>
        dsimp only [weight]
        rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (Nat.succ_pos value), List.prod_cons]
        exact Nat.mul_le_mul_right _ (by omega)
    calc
      weight value ≤ 9 * weight (value/10) := one
      _ ≤ 9 * (9^tail * weight ((value/10)/10^tail)) := Nat.mul_le_mul_left 9 (ih _)
      _ = _ := by simp only [Nat.div_div_eq_div_mul, Nat.pow_succ]; ac_rfl

def appendNines : ℕ → ℕ → ℕ
  | 0, v => v
  | e+1, v => appendNines e v * 10 + 9

theorem appendNines_size (e v : ℕ) : appendNines e v + 1 = (v+1) * 10^e := by
  induction e with
  | zero => simp [appendNines]
  | succ e ih =>
    calc
      appendNines (e+1) v + 1 = (appendNines e v + 1)*10 := by unfold appendNines; omega
      _ = _ := by rw [ih, pow_succ, Nat.mul_assoc]

theorem appendNines_weight (e v : ℕ) : weight (appendNines e v) = 9^e * weight v := by
  induction e with
  | zero => simp [appendNines]
  | succ e ih =>
    have step (x : ℕ) : weight (x*10+9) = 9 * weight x := by
      unfold weight
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : x*10+9 ≠ 0), List.prod_cons]
      rw [show (x*10+9)%10=9 by omega, show (x*10+9)/10=x by omega]
    rw [appendNines, step, ih, pow_succ]
    ac_rfl

theorem sum_digits (h : ℕ) (hp : 0 < h) :
    (∑ r ∈ range 10, weight (10*h+r)) = 45*weight h := by
  calc
    _ = ∑ r ∈ range 10, r * weight h := by
      apply sum_congr rfl
      intro r hr
      dsimp only [weight]
      rw [Nat.add_comm, Nat.digits_add 10 (by decide) r h (mem_range.mp hr)
        (Or.inr (ne_of_gt hp)), List.prod_cons]
    _ = _ := by rw [← sum_mul]; norm_num [sum_range_succ]

private theorem addRange_finset (f : ℕ → ℕ) (n : ℕ) :
    OMA.A093811Blocks.addRange f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [OMA.A093811Blocks.addRange]
  | succ n ih => rw [OMA.A093811Blocks.addRange, sum_range_succ, ih]

theorem interval_mass (L U a : ℕ) (hL : 0 < L) :
    (∑ v ∈ Ico (L*10^a) ((U+1)*10^a), weight v) =
      45^a * ∑ h ∈ Icc L U, weight h := by
  have each (h : ℕ) (hp : 0 < h) :
      OMA.A093811Blocks.addRange (fun r => weight (10*h+r)) 10 = 45*weight h :=
    (addRange_finset _ _).trans (sum_digits h hp)
  have core := OMA.A093811Blocks.interval_mass weight each L (U+1-L) a hL
  simp only [addRange_finset] at core
  rw [sum_Ico_eq_sum_range, ← Nat.sub_mul, ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  exact core

end OMA.A093811Tail
