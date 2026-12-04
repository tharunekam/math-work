/-
SPDX-License-Identifier: Apache-2.0
An explicit symmetric triangle-free graph with no independent copy of
type omega^(omega^4), obtained from the complete four-level word model.
This is one negative core of Erdős 592; it does not decide omega^3.
-/
import W19ScheduleAcceptance
import W19ScheduledNine
import W19FourCoreInterface
namespace W19FourCoreNegative
open Ordinal W19FourLevelExtraction W19PhysicalPair W19CanonicalSchedule
open W19PhysicalHeights W19FirstRunGraph
universe u

/-- Adjacency depends only on the individual two words. This interface
is useful for transferring a witnessed marked pair from another carrier. -/
theorem pattern_arc {x y : W4} (p : Pattern x y) :
    Arc (vertex physicalCodes x) (vertex physicalCodes y) := by
  obtain ⟨s⟩ := schedule p physicalCodes (fun w => (code_length w).symm)
  exact W19ScheduleAcceptance.arc s (W19ScheduledNine.physical_nine s)

theorem full_hits (S : Set W4) (hs : typeLT S = α 4) :
    ∃ x ∈ S, ∃ y ∈ S, Adj (vertex physicalCodes x) (vertex physicalCodes y) := by
  obtain ⟨x,hx,y,hy,⟨p⟩⟩ := full_pair S hs
  exact ⟨x,hx,y,hy,Or.inl (pattern_arc p)⟩

theorem negative :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (4 : ℕ)))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (4 : ℕ))) 3 :=
  W19FourCoreInterface.negative_of_hits (vertex physicalCodes) full_hits
end W19FourCoreNegative
