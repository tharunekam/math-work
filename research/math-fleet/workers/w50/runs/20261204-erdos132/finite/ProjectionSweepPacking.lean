module
public import ProjectionSweepMass
public section

namespace Erdos132.ProjectionSweep

/-- Separated positive events fit in an ordinary interval. The induction
distinguishes a single positive event from the case where a later one has
closed the previous gap. No cyclic enumeration of the nonempty events is
needed. -/
theorem mass_le_event_count (D : Nat) (d : Nat → Nat)
    (single : ∀ i, i<D → d i≤D)
    (apart : ∀ i j, i<j → j<D → 0<d i → 0<d j → d i+d j≤j-i) :
    prefixMass d D≤D := by
  have scan (k : Nat) (limit : k≤D) :
      prefixMass d k=0 ∨ (∃ i, i<k ∧ 0<d i ∧ prefixMass d k=d i) ∨
        (∃ i, i<k ∧ 0<d i ∧ prefixMass d k≤i) := by
    induction k with
    | zero => exact Or.inl (prefixMass_zero d)
    | succ k ih =>
      have before := ih (by omega)
      by_cases empty : d k=0
      · have eq : prefixMass d (k+1)=prefixMass d k := by simp [prefixMass_zero,prefixMass_succ,empty]
        rcases before with no|⟨i,hi,pos,eqi⟩|⟨i,hi,pos,small⟩
        · exact Or.inl (eq.trans no)
        · exact Or.inr (Or.inl ⟨i,by omega,pos,eq.trans eqi⟩)
        · exact Or.inr (Or.inr ⟨i,by omega,pos,eq.symm ▸ small⟩)
      · have positive : 0<d k := by omega
        rcases before with no|⟨i,hi,pos,eqi⟩|⟨i,hi,pos,small⟩
        · exact Or.inr (Or.inl ⟨k,by omega,positive,by simp [prefixMass_zero,prefixMass_succ,no]⟩)
        · have sep := apart i k hi (by omega) pos positive
          exact Or.inr (Or.inr ⟨k,by omega,positive,by simp only [prefixMass_zero,prefixMass_succ]; omega⟩)
        · have sep := apart i k hi (by omega) pos positive
          exact Or.inr (Or.inr ⟨k,by omega,positive,by simp only [prefixMass_zero,prefixMass_succ]; omega⟩)
  rcases scan D (by omega) with no|⟨i,hi,_,eq⟩|⟨i,hi,_,small⟩
  · omega
  · rw [eq]
    exact single i hi
  · omega

end Erdos132.ProjectionSweep

#print axioms Erdos132.ProjectionSweep.mass_le_event_count
