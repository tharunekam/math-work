import AmalgamationLevel9
import TerminalAtlas5521Geometry
import TerminalAtlas5522Geometry
import TerminalAtlas5523Geometry
import TerminalAtlas5524Geometry
namespace Erdos132.Amalgamation
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def parents : List Id := [5521,5522,5523,5524]
private theorem exhaust : ∀ i : Id, sites i=9 → kept i=true → i∈parents := by decide +kernel
theorem ten_classified (d : Colouring 10 4) (actual : Realizable d) : HasRepresentative Kept d := by
  apply step nine_classified _ d actual
  intro code membership r realization
  obtain ⟨j,size,same,tag⟩ := membership
  subst code
  have options := exhaust j size tag
  simp only [parents,List.mem_cons,List.not_mem_nil,or_false] at options
  rcases options with rfl|rfl|rfl|rfl
  · exact TerminalAtlas5521_physical r realization
  · exact TerminalAtlas5522_physical r realization
  · exact TerminalAtlas5523_physical r realization
  · exact TerminalAtlas5524_physical r realization
private theorem absent : ∀ j : Id, sites j≠10 := by decide +kernel
theorem ten_impossible (d : Colouring 10 4) : ¬ Realizable d := by
  intro h
  obtain ⟨_,⟨j,size,_,_⟩,_⟩ := ten_classified d h
  exact absent j size
end Erdos132.Amalgamation
#print axioms Erdos132.Amalgamation.ten_classified
#print axioms Erdos132.Amalgamation.ten_impossible
