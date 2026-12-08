import Mathlib

/-! The pair budget for a finite linear space, and consequences for the Fin 13 census. -/
namespace E19PairBudget
open Finset
open scoped BigOperators

theorem total_pairs {n : ℕ} (L : Finset (Finset (Fin n)))
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin n, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    ∑ b ∈ L, b.card.choose 2 = n.choose 2 := by
  classical
  have disjoint : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro p pa pb
    obtain ⟨sa,two⟩ := Finset.mem_powersetCard.mp pa
    obtain ⟨sb,_⟩ := Finset.mem_powersetCard.mp pb
    have sub : p ⊆ a ∩ b := fun v hv => Finset.mem_inter.mpr ⟨sa hv,sb hv⟩
    have le := Finset.card_le_card sub
    have bound := linear a ha b hb ne
    omega
  have allPairs : L.biUnion (fun b => b.powersetCard 2) = (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨b,_,inB⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp inB).2⟩
    · intro hp
      have two := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp two
      obtain ⟨b,hb,hi,hj⟩ := cover i j ne
      apply Finset.mem_biUnion.mpr
      exact ⟨b,hb,Finset.mem_powersetCard.mpr ⟨by simpa using And.intro hi hj,two⟩⟩
  have count := congrArg Finset.card allPairs
  simpa only [Finset.card_biUnion disjoint,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using count

def cost (b : Finset (Fin 13)) := b.card.choose 2 - 1

theorem savings (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b) :
    (∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b) + L.card = 78 := by
  classical
  have removeDoubles : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b = ∑ b ∈ L, cost b := by
    apply Finset.sum_filter_of_ne
    intro b hb nonzero
    have lower := minimum b hb
    by_contra! small
    have two : b.card = 2 := by omega
    exact nonzero (by simp [cost,two])
  have term (b : Finset (Fin 13)) (hb : b ∈ L) : cost b + 1 = b.card.choose 2 := by
    have pos := Nat.choose_pos (minimum b hb)
    unfold cost
    omega
  calc
    _ = (∑ b ∈ L, cost b) + ∑ _b ∈ L, 1 := by simp [removeDoubles]
    _ = ∑ b ∈ L, (cost b + 1) := Finset.sum_add_distrib.symm
    _ = ∑ b ∈ L, b.card.choose 2 := Finset.sum_congr rfl term
    _ = 78 := (total_pairs L linear cover).trans (by decide)

theorem budget_23 (L : Finset (Finset (Fin 13)))
    (minimum : ∀ a ∈ L, 2 ≤ a.card)
    (linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (cover : ∀ i j : Fin 13, i ≠ j → ∃ b ∈ L, i ∈ b ∧ j ∈ b)
    (size : 55 ≤ L.card) : ∑ b ∈ L.filter (fun b => 3 ≤ b.card), cost b ≤ 23 := by
  have exactTotal := savings L minimum linear cover
  omega

theorem six_size_sum (S : Finset (Finset (Fin 13)))
    (small : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5)
    (six : S.card = 6) (budget : ∑ b ∈ S, cost b ≤ 23) :
    ∑ b ∈ S, b.card ≤ 21 := by
  have each {r : ℕ} (lo : 3 ≤ r) (hi : r ≤ 5) : 3*r ≤ r.choose 2 - 1 + 7 := by
    interval_cases r <;> decide
  have linearBound : 3 * (∑ b ∈ S, b.card) ≤ (∑ b ∈ S, cost b) + 42 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ b ∈ S, (cost b + 7) :=
        Finset.sum_le_sum fun b hb => each (small b hb).1 (small b hb).2
      _ = _ := by simp [Finset.sum_add_distrib,six]
  omega

end E19PairBudget
#print axioms E19PairBudget.total_pairs
#print axioms E19PairBudget.savings
#print axioms E19PairBudget.budget_23
#print axioms E19PairBudget.six_size_sum
