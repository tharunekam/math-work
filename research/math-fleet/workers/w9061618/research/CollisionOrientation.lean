prelude
import PrefixCollisionDeletion
namespace DenseSidon.Sparse
/-- Every nontrivial repeated sum has a pair using its greatest entry and an
alternative pair using two strictly smaller entries. -/
theorem old_representation {P : Nat → Prop} {x : Nat} (h : collisionMaximum P x) :
    ∃ y u v, P y ∧ P u ∧ P v ∧ y≤x ∧ u<x ∧ v<x ∧ x+y=u+v := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,sum,nontrivial,eq⟩ := h
  have pick (i j : Nat) : max i j=i ∨ max i j=j := by
    cases Nat.le_total i j with
    | inl h => exact Or.inr (Nat.max_eq_right h)
    | inr h => exact Or.inl (Nat.max_eq_left h)
  have top : x=a ∨ x=b ∨ x=c ∨ x=d := by
    cases pick (max a b) (max c d) with
    | inl e => cases pick a b with
               | inl f => exact Or.inl (eq.trans (e.trans f))
               | inr f => exact Or.inr (Or.inl (eq.trans (e.trans f)))
    | inr e => cases pick c d with
               | inl f => exact Or.inr (Or.inr (Or.inl (eq.trans (e.trans f))))
               | inr f => exact Or.inr (Or.inr (Or.inr (eq.trans (e.trans f))))
  have ab : max a b≤x := eq.symm ▸ Nat.le_max_left _ _
  have cd : max c d≤x := eq.symm ▸ Nat.le_max_right _ _
  have ax := Nat.le_trans (Nat.le_max_left a b) ab
  have bx := Nat.le_trans (Nat.le_max_right a b) ab
  have cx := Nat.le_trans (Nat.le_max_left c d) cd
  have dx := Nat.le_trans (Nat.le_max_right c d) cd
  clear eq ab cd pick
  have ac : a≠c := fun e => nontrivial (Or.inl ⟨e,by omega⟩)
  have ad : a≠d := fun e => nontrivial (Or.inr ⟨e,by omega⟩)
  have bc : b≠c := fun e => nontrivial (Or.inr ⟨by omega,e⟩)
  have bd : b≠d := fun e => nontrivial (Or.inl ⟨by omega,e⟩)
  clear nontrivial
  rcases top with rfl|rfl|rfl|rfl
  · exact ⟨b,c,d,hb,hc,hd,by omega,by omega,by omega,sum⟩
  · exact ⟨a,c,d,ha,hc,hd,by omega,by omega,by omega,by omega⟩
  · exact ⟨d,a,b,hd,ha,hb,by omega,by omega,by omega,by omega⟩
  · exact ⟨c,a,b,hc,ha,hb,by omega,by omega,by omega,by omega⟩


end DenseSidon.Sparse
#print axioms DenseSidon.Sparse.old_representation
