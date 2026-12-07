prelude
import W868Draft.NonfoldData

namespace W868.SmallestNonfold.Data

/-- Indices of the explicit seven-vertex cover in the 29-edge witness. -/
def sevenCover (x : Fin 11) : Option (Fin 7) :=
  if h : 4 ≤ x.val then some ⟨x.val - 4, by omega⟩ else none

theorem sevenCover_unique : ∀ {x y : Fin 11} {i : Fin 7},
    sevenCover x = some i → sevenCover y = some i → x=y := by decide

theorem sevenCover_covers : ∀ x y : Fin 11,
    sevenCover x = none → sevenCover y = none → adjacency x y = false := by decide

end W868.SmallestNonfold.Data

#print axioms W868.SmallestNonfold.Data.sevenCover_unique
#print axioms W868.SmallestNonfold.Data.sevenCover_covers
