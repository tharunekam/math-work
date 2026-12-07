import AmalgamationLevel7
import TerminalAtlas5471Geometry
import TerminalAtlas5472Geometry
import TerminalAtlas5473Geometry
import TerminalAtlas5474Geometry
import TerminalAtlas5475Geometry
import TerminalAtlas5476Geometry
import TerminalAtlas5477Geometry
import TerminalAtlas5478Geometry
import TerminalAtlas5479Geometry
import TerminalAtlas5480Geometry
import TerminalAtlas5481Geometry
import TerminalAtlas5482Geometry
import TerminalAtlas5483Geometry
import TerminalAtlas5484Geometry
import TerminalAtlas5485Geometry
import TerminalAtlas5486Geometry
import TerminalAtlas5487Geometry
import TerminalAtlas5488Geometry
import TerminalAtlas5489Geometry
import TerminalAtlas5490Geometry
import TerminalAtlas5491Geometry
import TerminalAtlas5492Geometry
import TerminalAtlas5493Geometry
import TerminalAtlas5494Geometry
import TerminalAtlas5495Geometry
import TerminalAtlas5496Geometry
import TerminalAtlas5497Geometry
import TerminalAtlas5498Geometry
import TerminalAtlas5499Geometry
import TerminalAtlas5500Geometry
import TerminalAtlas5501Geometry
import TerminalAtlas5502Geometry
import TerminalAtlas5503Geometry
import TerminalAtlas5504Geometry
import TerminalAtlas5505Geometry
import TerminalAtlas5506Geometry
namespace Erdos132.Amalgamation
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def parents : List Id := [5471,5472,5473,5474,5475,5476,5477,5478,5479,5480,5481,5482,5483,5484,5485,5486,5487,5488,5489,5490,5491,5492,5493,5494,5495,5496,5497,5498,5499,5500,5501,5502,5503,5504,5505,5506]
private theorem exhaust : ∀ i : Id, sites i=7 → kept i=true → i∈parents := by decide +kernel
theorem eight_classified (d : Colouring 8 4) (actual : Realizable d) : HasRepresentative Kept d := by
  apply step seven_classified _ d actual
  intro code membership r realization
  obtain ⟨j,size,same,tag⟩ := membership
  subst code
  have options := exhaust j size tag
  simp only [parents,List.mem_cons,List.not_mem_nil,or_false] at options
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TerminalAtlas5471_physical r realization
  · exact TerminalAtlas5472_physical r realization
  · exact TerminalAtlas5473_physical r realization
  · exact TerminalAtlas5474_physical r realization
  · exact TerminalAtlas5475_physical r realization
  · exact TerminalAtlas5476_physical r realization
  · exact TerminalAtlas5477_physical r realization
  · exact TerminalAtlas5478_physical r realization
  · exact TerminalAtlas5479_physical r realization
  · exact TerminalAtlas5480_physical r realization
  · exact TerminalAtlas5481_physical r realization
  · exact TerminalAtlas5482_physical r realization
  · exact TerminalAtlas5483_physical r realization
  · exact TerminalAtlas5484_physical r realization
  · exact TerminalAtlas5485_physical r realization
  · exact TerminalAtlas5486_physical r realization
  · exact TerminalAtlas5487_physical r realization
  · exact TerminalAtlas5488_physical r realization
  · exact TerminalAtlas5489_physical r realization
  · exact TerminalAtlas5490_physical r realization
  · exact TerminalAtlas5491_physical r realization
  · exact TerminalAtlas5492_physical r realization
  · exact TerminalAtlas5493_physical r realization
  · exact TerminalAtlas5494_physical r realization
  · exact TerminalAtlas5495_physical r realization
  · exact TerminalAtlas5496_physical r realization
  · exact TerminalAtlas5497_physical r realization
  · exact TerminalAtlas5498_physical r realization
  · exact TerminalAtlas5499_physical r realization
  · exact TerminalAtlas5500_physical r realization
  · exact TerminalAtlas5501_physical r realization
  · exact TerminalAtlas5502_physical r realization
  · exact TerminalAtlas5503_physical r realization
  · exact TerminalAtlas5504_physical r realization
  · exact TerminalAtlas5505_physical r realization
  · exact TerminalAtlas5506_physical r realization
private theorem bounds : ∀ j : Id, sites j=8 → kept j=true → 5507≤j.val ∧ j.val≤5520 := by decide +kernel
theorem eight_models (d : Colouring 8 4) (h : Realizable d) :
    ∃ j : Id, 5507≤j.val ∧ j.val≤5520 ∧ Nonempty (Embedding (packed 8 (codes j)) d) := by
  obtain ⟨code,⟨j,size,eq,tag⟩,e⟩ := eight_classified d h
  obtain ⟨lower,upper⟩ := bounds j size tag
  exact ⟨j,lower,upper,eq.symm ▸ e⟩
end Erdos132.Amalgamation
#print axioms Erdos132.Amalgamation.eight_classified
#print axioms Erdos132.Amalgamation.eight_models
