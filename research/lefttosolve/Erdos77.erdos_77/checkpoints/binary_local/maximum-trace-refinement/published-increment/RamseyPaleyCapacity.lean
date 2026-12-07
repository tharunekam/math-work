import RamseyPaleyBase
import RamseyPaleyCapacityLower
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77PaleyCapacity

open Finset Erdos77PaleyBase Erdos77ProductAlteration

/-- The nine actual outside vertices carrying the dual point masses. -/
def pricedPoints : Finset ℕ := ([2,4,5,6,9,10,11,12,15] : List ℕ).toFinset

def oldFiber (i : Fin 10) : Finset ℕ := (witnessSet witnesses[i.val]!).toFinset

theorem one_coordinate :
    pricedPoints.card = 9 ∧ pricedPoints ⊆ outside.toFinset ∧
    ∀ i : Fin 10, (pricedPoints ∩ oldFiber i).card ≤ 2 := by decide +kernel

/-- The full Cartesian witness block comes from actual old Paley edges. -/
def oldBlock {s : ℕ} (I : Fin s → Fin 10) : Finset (Fin s → ℕ) :=
  Fintype.piFinset (fun j => oldFiber (I j))

/-- Transfer a finite block-packing bound to the actual Paley outsider
words and the ten indexed old-edge witnesses. -/
theorem exists_capped_of_numeric (s m : ℕ)
    (select : ∀ (V : Finset (Fin s → ℕ)) (blocks : Finset (Finset (Fin s → ℕ))),
      V.card = 9^s → blocks.card ≤ 10^s → (∀ B ∈ blocks, B ⊆ V ∧ B.card ≤ 2^s) →
      ∃ S ⊆ V, m ≤ S.card ∧ ∀ B ∈ blocks, (S ∩ B).card ≤ s) :
    ∃ S ⊆ Fintype.piFinset (fun _ : Fin s => outside.toFinset),
      m ≤ S.card ∧ ∀ I : Fin s → Fin 10, (S ∩ oldBlock I).card ≤ s := by
  classical
  let V := Fintype.piFinset (fun _ : Fin s => pricedPoints)
  let restricted (I : Fin s → Fin 10) :=
    Fintype.piFinset (fun j => pricedPoints ∩ oldFiber (I j))
  let blocks := univ.image restricted
  have vertices : V.card = 9^s := by
    rw [show V.card = pricedPoints.card ^ s from Fintype.card_piFinset_const _ _, one_coordinate.1]
  have num : blocks.card ≤ 10^s := by
    calc
      _ ≤ (univ : Finset (Fin s → Fin 10)).card := card_image_le
      _ = _ := by simp
  have small : ∀ B ∈ blocks, B ⊆ V ∧ B.card ≤ 2^s := by
    intro B hB
    obtain ⟨I, _, rfl⟩ := mem_image.mp hB
    constructor
    · intro x hx
      apply Fintype.mem_piFinset.mpr
      intro j
      exact (mem_inter.mp (Fintype.mem_piFinset.mp hx j)).1
    · calc
        _ = ∏ j : Fin s, (pricedPoints ∩ oldFiber (I j)).card := Fintype.card_piFinset _
        _ ≤ ∏ _j : Fin s, (2 : ℕ) := prod_le_prod' (fun j _ => one_coordinate.2.2 (I j))
        _ = _ := by simp
  obtain ⟨S, sub, size, cap⟩ := select V blocks vertices num small
  refine ⟨S, ?_, size, ?_⟩
  · intro x hx
    exact Fintype.mem_piFinset.mpr (fun j => one_coordinate.2.1 (Fintype.mem_piFinset.mp (sub hx) j))
  · intro I
    apply (card_le_card ?_).trans (cap (restricted I) (mem_image.mpr ⟨I, mem_univ _, rfl⟩))
    intro x hx
    obtain ⟨xs, xb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨xs, Fintype.mem_piFinset.mpr (fun j =>
      mem_inter.mpr ⟨Fintype.mem_piFinset.mp (sub xs) j, Fintype.mem_piFinset.mp xb j⟩)⟩

/-- In each positive tensor power, the same ten concrete Paley witnesses
admit a capped subset of outsider words with exponential rate at least 9/2. -/
theorem exists_capped_outsider_words (s : ℕ) (positive : 0 < s) :
    ∃ S ⊆ Fintype.piFinset (fun _ : Fin s => outside.toFinset),
      9^s/(16*2^s) ≤ S.card ∧ ∀ I : Fin s → Fin 10, (S ∩ oldBlock I).card ≤ s := exists_capped_of_numeric s _ (nine_two_capacity_lower s positive)

end Erdos77PaleyCapacity

#print axioms Erdos77PaleyCapacity.exists_capped_of_numeric
#print axioms Erdos77PaleyCapacity.one_coordinate
#print axioms Erdos77PaleyCapacity.exists_capped_outsider_words
