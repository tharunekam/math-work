import SixSupport12Hub
import E19PairBudget

/-! A spanning six-clique consumes enough pair budget to exclude every proper extension. -/
namespace E19Twelve
open scoped BigOperators

theorem spanning_six_isolated (F C : Finset (Finset (Fin 13))) (sub : C ⊆ F)
    (six : C.card = 6) (support : (C.biUnion id).card = 12)
    (sizes : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (linear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (budget : ∑ b ∈ F, E19PairBudget.cost b ≤ 23) : C = F := by
  classical
  have sizeC (a) (ha : a ∈ C) := sizes a (sub ha)
  have linC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => linear a (sub ha) b (sub hb)
  have budgetC : ∑ b ∈ C, E19PairBudget.cost b ≤ 23 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans budget
  obtain ⟨v,b,hb,q,hq,_,_,_,bsize,_,qsize,_⟩ :=
    six_line_sizes C six linC clique sizeC support (E19PairBudget.six_size_sum C sizeC six budgetC)
  have quad : 0 < (F.filter (fun a => a.card = 4)).card :=
    Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨sub (Finset.mem_of_mem_erase hq),qsize⟩⟩
  have five : 0 < (F.filter (fun a => a.card = 5)).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨sub hb,bsize⟩⟩
  have profile := E19PairBudget.profile F sizes
  exact Finset.eq_of_subset_of_card_le sub (by omega)

#print axioms spanning_six_isolated
end E19Twelve
