import Mathlib.Data.Fin.Basic

namespace W868.AlignedPetals

/-- Three oriented pair diagrams with the same equality table can only
share coordinates at identical positions. -/
theorem aligned_overlap {I X : Type*} (a b c : I → X)
    (hb : Function.Injective b)
    (habac : ∀ i j, a i = b j ↔ a i = c j)
    (habbc : ∀ i j, a i = b j ↔ b i = c j)
    (i j : I) (e : a i = b j) : i = j := by
  have ac : a i = c j := (habac i j).mp e
  have bc : b i = c j := (habbc i j).mp e
  exact hb ((bc.trans ac.symm).trans e)

/-- Every pairwise overlap is exactly the common core, at matching
positions. The equality of the three oriented tables is essential. -/
theorem common_core {I X : Type*} (a b c : I → X)
    (hb : Function.Injective b)
    (habac : ∀ i j, a i = b j ↔ a i = c j)
    (habbc : ∀ i j, a i = b j ↔ b i = c j)
    (i j : I) :
    (a i = b j ↔ i = j ∧ a i = b i ∧ b i = c i) ∧
    (a i = c j ↔ i = j ∧ a i = b i ∧ b i = c i) ∧
    (b i = c j ↔ i = j ∧ a i = b i ∧ b i = c i) := by
  have base : a i = b j ↔ i = j ∧ a i = b i ∧ b i = c i := by
    constructor
    · intro e
      have eq : i = j := aligned_overlap a b c hb habac habbc i j e
      subst j
      exact ⟨rfl, e, (habbc i i).mp e⟩
    · intro h
      rcases h with ⟨rfl, e, _⟩
      exact e
  exact ⟨base, (habac i j).symm.trans base, (habbc i j).symm.trans base⟩

end W868.AlignedPetals

#print axioms W868.AlignedPetals.aligned_overlap
#print axioms W868.AlignedPetals.common_core
