import TriangularWordCatalogue
import ThirteenOrbitRepresentatives

namespace Erdos132.TriangularRepresentativeIndex

open Erdos132.TriangularWordCatalogue (groups all_valid)
open Erdos132.TriangularWordModels (Model Valid)
open Erdos132.ThirteenWordOrbit (representative)

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

/-- Removing the three regular classes leaves contiguous groups of twelve
certified triangular rows, in the published representative order. -/
def offset (i : Fin 325) : Nat :=
  i.val - (if 151 < i.val then 1 else 0) - (if 213 < i.val then 1 else 0) -
    (if 214 < i.val then 1 else 0)

def selected (i : Fin 325) : Option Model := do
  let group ← groups[offset i / 12]?
  group[offset i % 12]?

def found (i : Fin 325) : Bool :=
  (selected i).any fun m => decide (m.word = representative i ∧ m.orbit = i.val)

theorem checked_index : ∀ i : Fin 325, i = 151 ∨ i = 213 ∨ i = 214 ∨ found i = true :=
  by decide +kernel

theorem model (i : Fin 325) (a : i ≠ 151) (b : i ≠ 213) (c : i ≠ 214) :
    ∃ m : Model, Valid m ∧ m.word = representative i ∧ m.orbit = i.val := by
  have yes := (((checked_index i).resolve_left a).resolve_left b).resolve_left c
  cases hg : groups[offset i / 12]? with
  | none => simp [found,selected,hg] at yes
  | some group =>
    cases hm : group[offset i % 12]? with
    | none => simp [found,selected,hg,hm] at yes
    | some m =>
      have label : m.word = representative i ∧ m.orbit = i.val := by
        simpa [found,selected,hg,hm] using yes
      exact ⟨m,all_valid group (List.mem_of_getElem? hg) m (List.mem_of_getElem? hm),label⟩

end Erdos132.TriangularRepresentativeIndex
#print axioms Erdos132.TriangularRepresentativeIndex.checked_index
#print axioms Erdos132.TriangularRepresentativeIndex.model
