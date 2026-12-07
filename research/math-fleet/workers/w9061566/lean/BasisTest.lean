import BasisCount

namespace Erdos28.Basis.Test

private def A (x : Nat) : Prop := x % 2 = 0 ∨ x = 1

private theorem covers (t : Nat) : ∃ x y, A x ∧ A y ∧ x+y=t := by
  by_cases he : t % 2 = 0
  · exact ⟨t,0,Or.inl he,Or.inl rfl,Nat.add_zero _⟩
  · refine ⟨t-1,1,Or.inl ?_,Or.inr rfl,?_⟩ <;> omega

example (N : Nat) : ∃ D : List Nat, D.Nodup ∧ (∀ x, x ∈ D ↔ x < N ∧ A x) ∧
    N ≤ D.length ^ 2 := by
  obtain ⟨D,nd,mem,h,_⟩ := prefix_lower A 0 N (fun t _ => covers t)
  exact ⟨D,nd,mem,by simpa using h⟩
end Erdos28.Basis.Test
