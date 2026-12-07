import W868Draft.IndependentSetBound
import W868Draft.NormalizedRegistry
import W868Draft.IndependentSetProfileCut

namespace W868.CriticalBlocks

open SimpleGraph W868.SatProfiles

/-- The two marked/unmarked parts with one colour form a single
independent set in the original host, so their total size is at most four. -/
theorem class_size_le_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (free : G.CliqueFree 4) (edges : Nat.card G.edgeSet ≤ 28)
    (low : ∀ x, 4 ≤ Nat.card (G.neighborSet x)) (hard : ¬G.Colorable 4)
    (size : Option (Fin 4 × Bool) → Nat) (e : (Σ t, Fin (size t)) ≃ V) (i : Fin 4)
    (indep : ∀ a b q r, ¬ G.Adj (e ⟨some (i,a),q⟩) (e ⟨some (i,b),r⟩)) :
    size (some (i,true)) + size (some (i,false)) ≤ 4 := by
  classical
  let I := Fin (size (some (i,true))) ⊕ Fin (size (some (i,false)))
  let tag : I → (Σ t, Fin (size t))
    | .inl x => ⟨some (i,true),x⟩
    | .inr y => ⟨some (i,false),y⟩
  have inject : Function.Injective tag := by
    intro a b
    cases a <;> cases b <;> simp [tag] <;> rintro rfl <;> rfl
  let pick : I ↪ V := (⟨tag,inject⟩ : I ↪ (Σ t, Fin (size t))).trans e.toEmbedding
  let S := Finset.univ.map pick
  have stable : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    cases a <;> cases b <;> exact indep _ _ _ _
  have bound := W868.IndependentDeletion.at_most_four G S free edges low hard stable
  simpa [S,I] using bound

/-- Every genuine normalized critical graph survives the registry's maximum
independent-class filter. -/
theorem actual_profile_passes {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (c : V → Fin 4)
    (off : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (seen : ∀ i : Fin 4, ∃ y, G.Adj v y ∧ c y = i)
    (order : Fintype.card V = 11 ∨ Fintype.card V = 12 ∨ Fintype.card V = 13)
    (budget : Fintype.card V * Nat.card (G.neighborSet v) ≤ 56)
    (free : G.CliqueFree 4) (edges : Nat.card G.edgeSet ≤ 28)
    (low : ∀ x, 4 ≤ Nat.card (G.neighborSet x)) (hard : ¬G.Colorable 4) :
    ∃ (size : Option (Fin 4 × Bool) → Nat) (e : (Σ t, Fin (size t)) ≃ V)
      (p : Equiv.Perm (Fin 4)), let shape :=
        (fourVector (fun i => size (some (p i,true)) + size (some (p i,false))),
         fourVector (fun i => size (some (p i,true))))
      shape ∈ (registry (Fintype.card V)).filter (fun q => !classAtLeastFive q) ∧
      (∀ i a b q r, ¬ G.Adj (e ⟨some (p i,a),q⟩) (e ⟨some (p i,b),r⟩)) := by
  obtain ⟨size,e,p,mem,_,_,_,stable⟩ := normalized_registry G v c off seen order budget
  refine ⟨size,e,p,List.mem_filter.mpr ⟨mem,?_⟩,stable⟩
  have bound := class_size_le_four G free edges low hard size e (p 3) (stable 3)
  have small : ¬ 5 ≤ size (some (p 3,true)) + size (some (p 3,false)) := by omega
  simp [classAtLeastFive,fourVector,small]

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.class_size_le_four
#print axioms W868.CriticalBlocks.actual_profile_passes
