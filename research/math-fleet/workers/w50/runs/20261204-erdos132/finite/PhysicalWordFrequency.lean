import FinitePaletteCensus
import WordFrequencyCensus
import SpectrumPacking
import EqualityPattern

namespace Erdos132.WordFrequency
open Finset
open Erdos132.ExtensionCensus (Plane three_rare_of_candidate)
open Erdos132.ThirteenCuts (Vertex colour)
open OMA.S_erdos_132 (rareDistances)

/-- Membership in the complete 10,099-word inventory, together with a
physical realization of its measurements on their finite palette, supplies three rare
distances in the realized thirteen-site set. -/
theorem realized_candidate {word k : ℕ}
    (member : ∃ group ∈ census, ∃ piece ∈ group, word ∈ piece)
    (f : Vertex ↪ Plane) (length : Fin k ↪ ℝ)
    (metric : ∀ i j : Vertex, i < j → ∃ c : Fin k,
      colour word i j = c.val ∧ dist (f i) (f j) = length c) :
    3 ≤ (rareDistances (univ.map f)).card :=
  three_rare_of_candidate census verified member f length metric

/-- An unlabelled point set inherits the census result once one of its
finite presentations has a listed word. -/
theorem realized_set {A : Finset Plane}
    (presented : ∃ p : Erdos132.SpectrumPacking.Presentation A,
      ∃ group ∈ census, ∃ piece ∈ group, p.word ∈ piece) :
    3 ≤ (rareDistances A).card := by
  obtain ⟨p,member⟩ := presented
  have bound := realized_candidate member p.site p.length p.measurements
  simpa only [p.site_range] using bound

/-- The edge-equality relation alone identifies the physical realization of
a catalogue word. No real labels or distances are supplied separately. -/
theorem realized_equality_pattern {word : ℕ}
    (member : ∃ group ∈ census, ∃ piece ∈ group, word ∈ piece) (f : Vertex ↪ Plane)
    (pattern : ∀ e g : Erdos132.PackedTriangle.Edge,
      Erdos132.EqualityPattern.code word e = Erdos132.EqualityPattern.code word g ↔
      Erdos132.EqualityPattern.radius f e = Erdos132.EqualityPattern.radius f g) :
    3 ≤ (rareDistances (univ.map f)).card :=
  Erdos132.EqualityPattern.three_rare f pattern (verified member)

end Erdos132.WordFrequency
#print axioms Erdos132.WordFrequency.realized_candidate
#print axioms Erdos132.WordFrequency.realized_set
#print axioms Erdos132.WordFrequency.realized_equality_pattern
