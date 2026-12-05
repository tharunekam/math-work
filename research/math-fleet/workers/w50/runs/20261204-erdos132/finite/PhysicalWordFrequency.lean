import FinitePaletteCensus
import WordFrequencyCensus

namespace Erdos132.WordFrequency
open Finset
open Erdos132.ExtensionCensus (Plane three_rare_of_candidate)
open Erdos132.ThirteenCuts (Vertex colour)
open OMA.S_erdos_132 (rareDistances)

/-- Membership in the complete 10,099-word inventory, together with a
physical realization of its seven-label measurements, supplies three rare
distances in the realized thirteen-site set. -/
theorem realized_candidate {word : ℕ}
    (member : ∃ group ∈ census, ∃ piece ∈ group, word ∈ piece)
    (f : Vertex ↪ Plane) (length : Fin 7 ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → ∃ c : Fin 7,
      colour word i j = c.val ∧ dist (f i) (f j) = length c) :
    3 ≤ (rareDistances (univ.map f)).card :=
  three_rare_of_candidate census verified member f length metric

end Erdos132.WordFrequency
#print axioms Erdos132.WordFrequency.realized_candidate
