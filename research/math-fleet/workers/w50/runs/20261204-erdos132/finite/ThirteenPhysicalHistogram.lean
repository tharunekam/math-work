import ExactHistogramCensus
import ExactCensusFrequency
import ThirteenCensusRealized

namespace Erdos132.PhysicalHistogram

open Finset
open Erdos132.WordFrequency (census)
open Erdos132.ExtensionCensus (Plane rareCount)
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open OMA.S_erdos_132 (rareDistances)

def words : List ℕ := (census.map List.flatten).flatten

private theorem listed {w : ℕ} (member : w ∈ words) :
    ∃ b ∈ census, ∃ p ∈ b, w ∈ p := by
  obtain ⟨block,whereBlock,within⟩ := List.mem_flatten.mp member
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp whereBlock
  subst block
  obtain ⟨p,hp,hw⟩ := List.mem_flatten.mp within
  exact ⟨b,hb,p,hp,hw⟩

def Pattern (w : ℕ) (f : Vertex ↪ Plane) : Prop :=
  ∀ e g : Edge, code w e = code w g ↔ radius f e = radius f g

noncomputable def counts (model : ℕ → (Vertex ↪ Plane)) : List ℕ :=
  words.map (fun w => (rareDistances (univ.map (model w))).card)

theorem exact_histogram (model : ℕ → (Vertex ↪ Plane))
    (physical : ∀ w ∈ words, Pattern w (model w)) :
    ([3,4,5,6,7].map (fun r => (counts model).count r)) = [4595,4997,495,3,9] := by
  have comparable : counts model = words.map (rareCount 13 8) := by
    apply List.map_congr_left
    intro w member
    exact Erdos132.ExactCensusFrequency.exact_octal w (model w) (physical w member)
  rw [comparable]
  change [Erdos132.CensusHistogram.hits 3 words,Erdos132.CensusHistogram.hits 4 words,
    Erdos132.CensusHistogram.hits 5 words,Erdos132.CensusHistogram.hits 6 words,
    Erdos132.CensusHistogram.hits 7 words] = [4595,4997,495,3,9]
  unfold words
  rw [Erdos132.CensusHistogram.ExactHistogramCensus.r3,Erdos132.CensusHistogram.ExactHistogramCensus.r4,
    Erdos132.CensusHistogram.ExactHistogramCensus.r5,Erdos132.CensusHistogram.ExactHistogramCensus.r6,
    Erdos132.CensusHistogram.ExactHistogramCensus.r7]

/-- There are simultaneous genuine thirteen-site realizations of every
catalogued word, and their physical rare-count histogram is independent
of which of these realizations is selected. -/
theorem attained :
    ∃ model : ℕ → (Vertex ↪ Plane), (∀ w ∈ words, Pattern w (model w)) ∧
      ([3,4,5,6,7].map (fun r => (counts model).count r)) = [4595,4997,495,3,9] := by
  classical
  have chooseModel (w : ℕ) : ∃ f : Vertex ↪ Plane, w ∈ words → Pattern w f := by
    by_cases member : w ∈ words
    · obtain ⟨f,real⟩ := Erdos132.ThirteenCensusExistence.realized (listed member)
      exact ⟨f,fun _ => real⟩
    · obtain ⟨f,_⟩ := Erdos132.ThirteenRegularRealization.regular151
      exact ⟨f,fun h => (member h).elim⟩
  choose model real using chooseModel
  exact ⟨model,real,exact_histogram model real⟩

end Erdos132.PhysicalHistogram
#print axioms Erdos132.PhysicalHistogram.exact_histogram
#print axioms Erdos132.PhysicalHistogram.attained
