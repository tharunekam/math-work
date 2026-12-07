import AmalgamationLevel8
import TerminalAtlas5507Geometry
import TerminalAtlas5508Geometry
import TerminalAtlas5509Geometry
import TerminalAtlas5510Geometry
import TerminalAtlas5511Geometry
import TerminalAtlas5512Geometry
import TerminalAtlas5513Geometry
import TerminalAtlas5514Geometry
import TerminalAtlas5515Geometry
import TerminalAtlas5516Geometry
import TerminalAtlas5517Geometry
import TerminalAtlas5518Geometry
import TerminalAtlas5519Geometry
import TerminalAtlas5520Geometry
namespace Erdos132.Amalgamation
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def parents : List Id := [5507,5508,5509,5510,5511,5512,5513,5514,5515,5516,5517,5518,5519,5520]
private theorem exhaust : ∀ i : Id, sites i=8 → kept i=true → i∈parents := by decide +kernel
theorem nine_classified (d : Colouring 9 4) (actual : Realizable d) : HasRepresentative Kept d := by
  apply step eight_classified _ d actual
  intro code membership r realization
  obtain ⟨j,size,same,tag⟩ := membership
  subst code
  have options := exhaust j size tag
  simp only [parents,List.mem_cons,List.not_mem_nil,or_false] at options
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TerminalAtlas5507_physical r realization
  · exact TerminalAtlas5508_physical r realization
  · exact TerminalAtlas5509_physical r realization
  · exact TerminalAtlas5510_physical r realization
  · exact TerminalAtlas5511_physical r realization
  · exact TerminalAtlas5512_physical r realization
  · exact TerminalAtlas5513_physical r realization
  · exact TerminalAtlas5514_physical r realization
  · exact TerminalAtlas5515_physical r realization
  · exact TerminalAtlas5516_physical r realization
  · exact TerminalAtlas5517_physical r realization
  · exact TerminalAtlas5518_physical r realization
  · exact TerminalAtlas5519_physical r realization
  · exact TerminalAtlas5520_physical r realization
private theorem bounds : ∀ j : Id, sites j=9 → kept j=true → 5521≤j.val ∧ j.val≤5524 := by decide +kernel
theorem nine_models (d : Colouring 9 4) (h : Realizable d) :
    ∃ j : Id, 5521≤j.val ∧ j.val≤5524 ∧ Nonempty (Embedding (packed 9 (codes j)) d) := by
  obtain ⟨code,⟨j,size,eq,tag⟩,e⟩ := nine_classified d h
  obtain ⟨lower,upper⟩ := bounds j size tag
  exact ⟨j,lower,upper,eq.symm ▸ e⟩
end Erdos132.Amalgamation
#print axioms Erdos132.Amalgamation.nine_classified
#print axioms Erdos132.Amalgamation.nine_models
