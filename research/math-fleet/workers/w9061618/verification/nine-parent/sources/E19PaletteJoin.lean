import E19PaletteDecision

namespace E19PaletteJoin
open E19PaletteDecision

def CoveredList (models : List (List Nat)) : Prop := ∀ m ∈ models, Covered m

theorem page_models (page : List (List Nat × Verdict)) (verified : ∀ p ∈ page, Covered p.1) :
    CoveredList (page.map Prod.fst) := by
  intro m hm
  obtain ⟨p,member,rfl⟩ := List.mem_map.mp hm
  exact verified p member

theorem append {left right : List (List Nat)} (a : CoveredList left) (b : CoveredList right) :
    CoveredList (left ++ right) := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact a _ h
  · exact b _ h

end E19PaletteJoin
#print axioms E19PaletteJoin.page_models
#print axioms E19PaletteJoin.append
