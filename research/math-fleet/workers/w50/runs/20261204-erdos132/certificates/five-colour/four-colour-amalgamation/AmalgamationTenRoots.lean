import TerminalAtlas5521Geometry
import TerminalAtlas5522Geometry
import TerminalAtlas5523Geometry
import TerminalAtlas5524Geometry
namespace Erdos132.Amalgamation
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem absent : ∀ j : Id, sites j≠10 := by decide +kernel
private theorem which : ∀ j : Id, 5521≤j.val → j.val≤5524 →
    j=5521 ∨ j=5522 ∨ j=5523 ∨ j=5524 := by decide +kernel

/-- None of the four nine-site planar templates has a ten-site extension
using its four colours. The four branches include all possible edge colours
to the extra site. -/
theorem no_nine_model_extends (j : Id) (lo : 5521≤j.val) (hi : j.val≤5524)
    (r : Fin 9→Fin 4) : ¬Realizable (addRow (packed 9 (codes j)) r) := by
  intro physical
  have represented : HasRepresentative Kept (addRow (packed 9 (codes j)) r) := by
    rcases which j lo hi with rfl|rfl|rfl|rfl
    · exact TerminalAtlas5521_physical r physical
    · exact TerminalAtlas5522_physical r physical
    · exact TerminalAtlas5523_physical r physical
    · exact TerminalAtlas5524_physical r physical
  obtain ⟨_,⟨k,size,_,_⟩,_⟩ := represented
  exact absent k size

end Erdos132.Amalgamation
#print axioms Erdos132.Amalgamation.no_nine_model_extends
