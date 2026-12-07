module
prelude
public import GapDictionaryBudget

@[expose] public section
namespace Erdos41.GapCoverCore
open GapDictionaryBudget PositiveGapWord

theorem pair_mem (xs : List Nat) (inc : xs.Pairwise (·<·)) (e : Edge) :
    e∈pairs xs ↔ e.1∈xs ∧ e.2∈xs ∧ e.2<e.1 := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp inc
    simp only [pairs,List.mem_append,List.mem_map,List.mem_cons,ih sorted]
    constructor
    · rintro (⟨y,hy,h⟩|⟨hi,lo,lt⟩)
      · subst e
        exact ⟨Or.inr hy,Or.inl rfl,first y hy⟩
      · exact ⟨Or.inr hi,Or.inr lo,lt⟩
    · rintro ⟨hi,lo,lt⟩
      rcases hi with eq|hi
      · rcases lo with eq₂|lo
        · omega
        · have := first e.2 lo; omega
      · rcases lo with eq|lo
        · exact Or.inl ⟨e.1,hi,Prod.ext rfl eq.symm⟩
        · exact Or.inr ⟨hi,lo,lt⟩

/-- Simultaneously small translation and exception budgets control the actual rank. -/
theorem rank {n k q h : Nat} (K : k≤h) (Q : q≤h^2)
    (budget : 3*n^2≤3*n+8*n*k+6*q) : n≤4*h+1 := by
  apply Nat.le_of_not_gt
  intro bad
  have hn : 3*h≤n := by omega
  have h₂ := Nat.mul_le_mul_right h hn
  have hk := Nat.mul_le_mul_left (8*n) K
  have eq₁ : (3*h)*h=3*h^2 := by grind
  have eq₂ : 3*n^2=n*(3*n) := by grind
  have eq₃ : 3*n+8*n*h+2*(n*h)=n*(3+10*h) := by grind
  have b : n*(3*n)≤n*(3+10*h) := by omega
  have := Nat.le_of_mul_le_mul_left b (show 0<n by omega)
  omega

end Erdos41.GapCoverCore
#print axioms Erdos41.GapCoverCore.pair_mem
#print axioms Erdos41.GapCoverCore.rank
