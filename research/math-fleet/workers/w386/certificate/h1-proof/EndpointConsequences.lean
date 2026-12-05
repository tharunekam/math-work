import EndpointPair

/-! These two central neighboring colors are determined by the exclusion of a true five-chain.
This makes the six-sign formulation and its four-sign abbreviated form equivalent. -/
namespace W386EndpointConsequences
open W40Coloring

theorem neighbor_colors {g : Coloring} (a : g 6 7 8 = true) (b : g 7 8 9 = true)
    (no : ¬ Outcome g) : g 5 6 7 = false ∧ g 8 9 10 = false := by
  constructor
  · cases h : g 5 6 7 with
    | false => rfl
    | true => exact (no (Or.inl ⟨5,6,7,8,9,by decide,by decide,by decide,by decide,h,a,b⟩)).elim
  · cases h : g 8 9 10 with
    | false => rfl
    | true => exact (no (Or.inl ⟨6,7,8,9,10,by decide,by decide,by decide,by decide,a,b,h⟩)).elim

theorem exactly_remaining :
    (∀ g : Coloring, Packet g → g 6 7 8 = true → g 7 8 9 = true →
      g 5 6 7 = false → g 8 9 10 = false → g 2 3 4 = false → g 11 12 13 = false → Outcome g) ↔
    (∀ g : Coloring, Packet g → g 6 7 8 = true → g 7 8 9 = true →
      g 2 3 4 = false → g 11 12 13 = false → g 4 6 8 = false → g 7 9 11 = false → Outcome g) := by
  constructor
  · intro full g hp a b e f _ _
    apply Classical.byContradiction;intro no
    obtain ⟨c,d⟩:=neighbor_colors a b no
    exact no (full g hp a b c d e f)
  · intro ff g hp a b _ _ e f
    apply Classical.byContradiction;intro no
    obtain ⟨x,y⟩:=W386EndpointSymmetry.both_false hp a b e f no
    exact no (ff g hp a b e f x y)

#print axioms neighbor_colors
#print axioms exactly_remaining
end W386EndpointConsequences
