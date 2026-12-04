module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic

public section
namespace Erdos132.IncidenceBudget
open Finset

variable {ι α : Type*} [DecidableEq α]

/-- The excess incidence count is at most the sum of the pairwise overlap budgets.
The index type allows several sets to be tracked independently. -/
theorem sum_card_le_union_add (I : Finset ι) (B : ι → Finset α) (r : ℕ)
    (overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ r) :
    ∑ i ∈ I, (B i).card ≤ (I.biUnion B).card + r * I.card.choose 2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hI : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ r := by
      intro i hi j hj
      exact overlap i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have haI : ∀ i ∈ I, (B a ∩ B i).card ≤ r := by
      intro i hi
      exact overlap a (mem_insert_self ..) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have inter_bound : (B a ∩ I.biUnion B).card ≤ r * I.card := by
      rw [Finset.inter_biUnion]
      calc
        _ ≤ ∑ i ∈ I, (B a ∩ B i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ I, r := Finset.sum_le_sum haI
        _ = _ := by simp [Nat.mul_comm]
    have union_id := card_union_add_card_inter (B a) (I.biUnion B)
    have old := ih hI
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha,
      Nat.choose_succ_succ' I.card 1, Nat.choose_one_right, Nat.mul_add]
    change _ ≤ (B a ∪ I.biUnion B).card + (r * I.card + r * I.card.choose 2)
    omega

/-- In particular, if distinct sets meet in at most two points, their total
incidence count costs at most two extra incidences per unordered pair of indices. -/
theorem sum_card_le_ambient_add_twice_choose (A : Finset α) (I : Finset ι)
    (B : ι → Finset α) (sub : ∀ i ∈ I, B i ⊆ A)
    (overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ 2) :
    ∑ i ∈ I, (B i).card ≤ A.card + 2 * I.card.choose 2 := by
  apply (sum_card_le_union_add I B 2 overlap).trans
  exact Nat.add_le_add_right (Finset.card_le_card (Finset.biUnion_subset.mpr sub)) _

end Erdos132.IncidenceBudget

#print axioms Erdos132.IncidenceBudget.sum_card_le_union_add
#print axioms Erdos132.IncidenceBudget.sum_card_le_ambient_add_twice_choose
