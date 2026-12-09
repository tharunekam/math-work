import E19PalettePigeonhole

namespace E19PrunedH3Assembly
open E19CensusInduction E19CensusOrder E19PaletteTransport E19Unordered

def ExactAt (rank : Nat) : Prop :=
  ∀ rows : List Nat, Legal rows → rows.Nodup → rows.length = rank → Classified rows

theorem transport {left right : List Nat} (arrow : Equivalent 12 left right)
    (h : Classified right) : Classified left := by
  rcases h with missing | five | ⟨model,code,equiv,verified⟩
  · exact Or.inl (missing_of_equivalent arrow missing)
  · exact Or.inr (Or.inl (coloring_of_equivalent arrow five))
  · exact Or.inr (Or.inr ⟨model,code,E19Unordered.trans arrow equiv,verified⟩)

theorem all_geometry (six : ExactAt 6) (seven : ExactAt 7) (eight : ExactAt 8)
    (nine : ExactAt 9) (ten : ExactAt 10) (eleven : ExactAt 11) :
    ∀ rows : List Nat, Geometry rows → Classified rows := by
  apply E19PalettePigeonhole.only_six_through_eleven
  intro rows geometry lower upper
  obtain ⟨ordered,permutation,legal⟩ := arrange geometry
  have nd := permutation.nodup geometry.distinct
  have lengthEq := permutation.length_eq
  apply transport (equivalent_of_perm permutation)
  have ranks : ordered.length = 6 ∨ ordered.length = 7 ∨ ordered.length = 8 ∨
      ordered.length = 9 ∨ ordered.length = 10 ∨ ordered.length = 11 := by omega
  rcases ranks with a | a | a | a | a | a
  · exact six _ legal nd a
  · exact seven _ legal nd a
  · exact eight _ legal nd a
  · exact nine _ legal nd a
  · exact ten _ legal nd a
  · exact eleven _ legal nd a

end E19PrunedH3Assembly
#print axioms E19PrunedH3Assembly.transport
#print axioms E19PrunedH3Assembly.all_geometry
