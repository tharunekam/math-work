import HornClosure

namespace Erdos77OneColorSelection

variable {I V : Type*}

def Selected (pick : I → V) (v : V) : Prop := ∃ i, pick i = v

theorem selected_hits (R : I → Finset V) (pick : I → V)
    (h : ∀ i, pick i ∈ R i) (i : I) :
    ∃ v ∈ R i, Selected pick v := by
  exact ⟨pick i, h i, i, rfl⟩

theorem opposite_violation_iff (pick : I → V) (B : Finset V) :
    (∀ v ∈ B, Selected pick v) ↔
      ∀ v ∈ B, ∃ i, pick i = v := by
  rfl

theorem chosen_indices (pick : I → V) (B : Finset V)
    (h : ∀ v ∈ B, Selected pick v) :
    ∃ f : ↥B → I, Function.Injective f ∧
      ∀ v : ↥B, pick (f v) = (v : V) := by
  classical
  let f : ↥B → I := fun v => Classical.choose (h v v.property)
  have hf (v : ↥B) : pick (f v) = (v : V) :=
    Classical.choose_spec (h v v.property)
  refine ⟨f, ?_, hf⟩
  intro v w hv
  apply Subtype.ext
  exact (hf v).symm.trans ((congrArg pick hv).trans (hf w))

theorem index_support_disjoint [DecidableEq V] [Fintype I]
    (R : I → Finset V) (B : Finset V)
    (hlinear : ∀ i, ∀ p ∈ B, ∀ q ∈ B, p ∈ R i → q ∈ R i → p = q)
    {p q : V} (hp : p ∈ B) (hq : q ∈ B) (hne : p ≠ q) :
    Disjoint (Finset.univ.filter fun i => p ∈ R i)
      (Finset.univ.filter fun i => q ∈ R i) := by
  apply Finset.disjoint_left.mpr
  intro i hip hiq
  exact hne (hlinear i p hp q hq (Finset.mem_filter.mp hip).2
    (Finset.mem_filter.mp hiq).2)

end Erdos77OneColorSelection

#print axioms Erdos77OneColorSelection.selected_hits
#print axioms Erdos77OneColorSelection.opposite_violation_iff
#print axioms Erdos77OneColorSelection.chosen_indices
#print axioms Erdos77OneColorSelection.index_support_disjoint
