module
prelude
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Erdos41.SixSlotLedger
open scoped BigOperators

def slotPairs : Finset (Fin 6 × Fin 6) := Finset.univ.filter (fun ij => ij.1<ij.2)

theorem pair_count : slotPairs.card=15 := by decide +kernel

noncomputable def distinctMass {Ω ι : Type} (rows : Finset Ω)
    (slot : Ω → Fin 6 → ι) (weight : Ω → Nat) : Nat := by
  classical
  exact ∑ r ∈ rows,if Function.Injective (slot r) then weight r else 0

/-- All weighted six-slot records, subtracting exactly the records with six
distinct slots. Every possible repeated pair has its own supplied budget. -/
theorem subtract {Ω ι : Type} [DecidableEq ι] (rows : Finset Ω)
    (slot : Ω → Fin 6 → ι) (weight : Ω → Nat) (budget : Fin 6 × Fin 6 → Nat)
    (small : ∀ ij∈slotPairs,(∑ r ∈ rows,if slot r ij.1=slot r ij.2 then weight r else 0)≤budget ij) :
    (∑ r ∈ rows,weight r)≤distinctMass rows slot weight+∑ ij ∈ slotPairs,budget ij := by
  classical
  have point (r : Ω) : weight r≤(if Function.Injective (slot r) then weight r else 0)+
      ∑ ij ∈ slotPairs,if slot r ij.1=slot r ij.2 then weight r else 0 := by
    by_cases clean : Function.Injective (slot r)
    · simp only [if_pos clean]
      exact Nat.le_add_right _ _
    · have bad : ∃ i j : Fin 6,i≠j ∧ slot r i=slot r j := by
        by_contra absent
        apply clean
        intro i j e
        by_contra ne
        exact absent ⟨i,j,ne,e⟩
      obtain ⟨i,j,ne,same⟩ := bad
      obtain ⟨a,b,lt,e⟩ : ∃ a b : Fin 6,a<b ∧ slot r a=slot r b := by
        rcases lt_or_gt_of_ne ne with h|h
        · exact ⟨i,j,h,same⟩
        · exact ⟨j,i,h,same.symm⟩
      have mem : (a,b)∈slotPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩
      have single := Finset.single_le_sum (f:=fun ij : Fin 6 × Fin 6 =>
        if slot r ij.1=slot r ij.2 then weight r else 0) (fun _ _ => Nat.zero_le _) mem
      simpa only [if_neg clean,Nat.zero_add,if_pos e] using single
  calc
    _ ≤ ∑ r ∈ rows,((if Function.Injective (slot r) then weight r else 0)+
        ∑ ij ∈ slotPairs,if slot r ij.1=slot r ij.2 then weight r else 0) :=
      Finset.sum_le_sum (fun r _ => point r)
    _ = distinctMass rows slot weight+
        ∑ ij ∈ slotPairs,∑ r ∈ rows,if slot r ij.1=slot r ij.2 then weight r else 0 := by
      unfold distinctMass
      rw [Finset.sum_add_distrib,Finset.sum_comm (s:=rows) (t:=slotPairs)]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      by_cases h : Function.Injective (slot r) <;> simp [h]
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum small) _

theorem fifteen {Ω ι : Type} [DecidableEq ι] (rows : Finset Ω) (slot : Ω → Fin 6 → ι)
    (weight : Ω → Nat) (K : Nat)
    (small : ∀ ij∈slotPairs,(∑ r ∈ rows,if slot r ij.1=slot r ij.2 then weight r else 0)≤K) :
    (∑ r ∈ rows,weight r)≤distinctMass rows slot weight+15*K := by
  have h := subtract rows slot weight (fun _ => K) small
  simp only [Finset.sum_const,pair_count] at h
  change (∑ r ∈ rows,weight r) ≤ distinctMass rows slot weight + 15 * K at h
  exact h

end Erdos41.SixSlotLedger
#print axioms Erdos41.SixSlotLedger.pair_count
#print axioms Erdos41.SixSlotLedger.subtract
#print axioms Erdos41.SixSlotLedger.fifteen
