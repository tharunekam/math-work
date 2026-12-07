import FleetHelpers.FullStarColourNecessity

namespace FleetHelpers.FullStarCharacterization
open Finset FleetHelpers.TwoColourCompletion FleetHelpers.FullStarColourNecessity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A clique-free old family has a full-codegree extension attaining the pair
counting bound exactly when its pairs admit a bichromatic colouring on every edge. -/
theorem iffColourable (F : Finset (Finset V)) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) :
    (∃ G : Finset (Finset (Enlarged V)), G.IsUniform 3 ∧
      ¬G.ContainsCompleteHypergraph 3 4 ∧ (∀ v : V,two v∈G) ∧ base G=F ∧
      G.card=F.card+(Fintype.card V).choose 2+Fintype.card V) ↔
      ∃ paint : Finset V→Bool,bichromatic F paint := by
  classical
  constructor
  · rintro ⟨G,unif,noTet,full,oldF,count⟩
    refine ⟨red G,?_⟩
    rw [← oldF]
    apply atCapacity G unif noTet full
    rw [oldF,count]
  · rintro ⟨paint,mixed⟩
    let G := completion F paint
    have oldF : base G=F := by
      ext T
      constructor
      · intro h
        exact (oldMember F paint T).mp (mem_filter.mp h).2
      · intro h
        exact mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _,u T h⟩,(oldMember F paint T).mpr h⟩
    refine ⟨G,TwoColourCompletion.uniform F u paint,free F safe paint mixed,?_,oldF,cardCompletion F paint⟩
    intro v
    exact mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)

end FleetHelpers.FullStarCharacterization
