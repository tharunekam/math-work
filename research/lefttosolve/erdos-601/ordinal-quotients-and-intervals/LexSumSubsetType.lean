import CanonicalEHM

/-! Order types of subsets of ordered disjoint sums. -/

namespace OrdinalRay

open Ordinal Set

/-- A subset of an ordered disjoint sum has order type equal to the ordered
sum of the types of its two preimages. Either preimage may be empty. -/
theorem lex_sum_subset_type {X Y : Type} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (S : Set (X ⊕ₗ Y)) :
    typeLT S = typeLT ((fun x : X => toLex (Sum.inl x : X ⊕ Y)) ⁻¹' S) +
      typeLT ((fun y : Y => toLex (Sum.inr y : X ⊕ Y)) ⁻¹' S) := by
  let l : X → X ⊕ₗ Y := fun x => toLex (Sum.inl x)
  let r : Y → X ⊕ₗ Y := fun y => toLex (Sum.inr y)
  let A := l ⁻¹' S
  let B := r ⁻¹' S
  have split : S = (l '' A) ∪ (r '' B) := by
    ext z
    constructor
    · intro hz
      cases z with | _ tag =>
        cases tag with
        | inl x => exact Or.inl ⟨x, hz, rfl⟩
        | inr y => exact Or.inr ⟨y, hz, rfl⟩
    · rintro (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
      · exact hx
      · exact hy
  have first : StrictMono l := fun _ _ h => Sum.Lex.inl h
  have second : StrictMono r := fun _ _ h => Sum.Lex.inr h
  calc
    typeLT S = typeLT ((l '' A) ∪ (r '' B) : Set (X ⊕ₗ Y)) := congrArg (fun T : Set _ => typeLT T) split
    _ = typeLT (l '' A) + typeLT (r '' B) := OMA.Erdos601EHM.typeLT_union_le_add (by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
      exact Sum.Lex.sep x y)
    _ = _ := by rw [OMA.Erdos601EHM.typeLT_image_strictMono first,
      OMA.Erdos601EHM.typeLT_image_strictMono second]

end OrdinalRay

#print axioms OrdinalRay.lex_sum_subset_type
