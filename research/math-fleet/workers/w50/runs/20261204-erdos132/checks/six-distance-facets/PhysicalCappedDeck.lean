import ExactCappedWord
import CappedSmallWordParents

namespace Erdos132.ExactCappedWord
open Erdos132.ElevenTemplateBudget
open Erdos132.ScarceColourCover (Plane)
open Erdos132.CyclicSmallWords (bare11 hue)
open Erdos132.CappedSmallParents (regular_eleven_model)
open Erdos132.EndpointDeletions (regularImage)

set_option maxRecDepth 100000 in
theorem closing_is_bare : ∀ i j : Fin 11, i≠j →
    starColour word139 closingStar i j=hue bare11 i j := by decide

/-- Every physical realization of a capped compatible ten-site deck is the
regular eleven-gon. The unique star matches the bare cyclic word literally. -/
theorem regular_from_ten_site_deck (A : Finset Plane) (p : Fin 11 ↪ Plane)
    (sites : ∀ z,z∈A ↔ ∃ i, p i=z) (v : Nat → ℝ) (w incoming : List Nat)
    (listed : w∈words) (ten : incoming.length=10) (valid : ∀ k∈incoming, k∈colors)
    (cards : ∀ pair∈withStar w incoming, ∃ c∈models,
      extremes (deleted (histogram (w++incoming)) pair.1 pair.2)=extremes c.base)
    (localCap : (extremes (histogram (w++incoming))).2≤13)
    (measured : ∀ i j, i≠j → dist (p i) (p j)=v (starColour w incoming i j)) : regularImage 11 A := by
  obtain ⟨rfl,rfl⟩ := one_extension w incoming listed ten valid cards localCap
  apply regular_eleven_model
  refine ⟨p,sites,v,?_⟩
  intro i j ne
  exact (measured i j ne).trans (congrArg v (closing_is_bare i j ne))

end Erdos132.ExactCappedWord
#print axioms Erdos132.ExactCappedWord.closing_is_bare
#print axioms Erdos132.ExactCappedWord.regular_from_ten_site_deck
