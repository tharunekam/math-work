import CardinalityFloor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat

/-! The registered product inequality in @ApolloLaboratory's valuation-six child. -/
open Finset
open scoped BigOperators

namespace E1052CardFloor
theorem registered_floor {S : Finset ℕ} {z : ℕ}
    (cardLo : 4 ≤ S.card) (cardHi : S.card ≤ 16)
    (adm : ∀ w ∈ S, S.card + 3 ≤ w)
    (budget : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (first : 13313 ∈ S) (second : 39937 ∈ S) (member : z ∈ S)
    (distinctFirst : z ≠ 13313) (distinctSecond : z ≠ 39937) :
    floor S.card ≤ z := by
  let f : ℕ → ℚ := fun w => ((w : ℚ)+1)/((w : ℚ)-2-(S.card : ℚ))
  have castDen (w : ℕ) (hw : w ∈ S) :
      ((w-2-S.card:ℕ):ℚ) = (w:ℚ)-2-(S.card:ℚ) := by
    have h := adm w hw
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rfl
  have positive (w : ℕ) (hw : w ∈ S) : (0 : ℚ) < (w : ℚ)-2-(S.card : ℚ) := by
    rw [← castDen w hw]
    exact Nat.cast_pos.mpr (by have h := adm w hw; omega)
  have one (w : ℕ) (hw : w ∈ S) : 1 ≤ f w := by
    change 1 ≤ ((w : ℚ)+1)/((w : ℚ)-2-(S.card : ℚ))
    rw [le_div_iff₀ (positive w hw), one_mul, ← castDen w hw]
    change ((w-2-S.card:ℕ):ℚ) ≤ (w:ℚ)+1
    rw [←Nat.cast_one, ←Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  have incl : ({13313,39937,z} : Finset ℕ) ⊆ S := by
    intro n hn
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact first
    · exact second
    · exact member
  have small : ∏ i ∈ ({13313,39937,z} : Finset ℕ), f i ≤ ∏ i ∈ S, f i :=
    Finset.prod_le_prod_of_subset_of_one_le incl
    (fun w hw => (zero_le_one.trans (one w (incl hw))))
    (fun w hw _ => one w hw)
  have bound : ∏ i ∈ ({13313,39937,z} : Finset ℕ), f i ≤ 2101/2097 := small.trans budget
  have apartFirst : (13313 : ℕ) ∉ ({39937,z} : Finset ℕ) := by
    simp [Ne.symm distinctFirst]
  have apartSecond : (39937 : ℕ) ∉ ({z} : Finset ℕ) := by
    simpa only [Finset.mem_singleton] using Ne.symm distinctSecond
  rw [Finset.prod_insert apartFirst, Finset.prod_insert apartSecond, Finset.prod_singleton] at bound
  change (13314 / ((13313 : ℚ)-2-(S.card:ℚ))) *
    ((39938 / ((39937 : ℚ)-2-(S.card:ℚ))) * (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤
      2101/2097 at bound
  have p1 : (0:ℚ) < 13313-2-(S.card:ℚ) := positive 13313 first
  have p2 : (0:ℚ) < 39937-2-(S.card:ℚ) := positive 39937 second
  rw [← mul_assoc, div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (mul_pos p1 p2) (positive z member)) (by decide)] at bound
  apply floor_from_product cardLo cardHi (adm z member)
  have aSub : ((13311-S.card:ℕ):ℚ) = (13313:ℚ)-2-(S.card:ℚ) := castDen 13313 first
  have bSub : ((39935-S.card:ℕ):ℚ) = (39937:ℚ)-2-(S.card:ℚ) := castDen 39937 second
  apply (Nat.cast_le (α := ℚ)).mp
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [aSub, bSub, castDen z member]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using bound

#print axioms registered_floor
end E1052CardFloor
