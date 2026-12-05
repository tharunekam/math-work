import ExtensionCensusCore
import OMAStatements.S_erdos_132

namespace Erdos132.ExtensionCensus

open Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Numbered length classes carrying exactly the directed edge counts of a
packed upper triangle. The numbering is allowed to extend beyond the used palette. -/
structure Encoding (A : Finset Plane) (n k word : ℕ) where
  size : A.card = n
  length : ℕ ↪ ℝ
  counts : ∀ i < k, (A.offDiag.filter (fun p => dist p.1 p.2 = length i)).card =
    2 * occurrences i (n*(n-1)/2) word

/-- Each positive infrequent label supplies a distinct official rare distance. -/
theorem frequency_transport {A : Finset Plane} {n k word : ℕ} (data : Encoding A n k word) :
    rareCount n k word ≤ (rareDistances A).card := by
  classical
  let ids := (List.range k).filter (fun i => decide
    (0 < occurrences i (n*(n-1)/2) word ∧ occurrences i (n*(n-1)/2) word ≤ n))
  have distinct : ids.Nodup := List.nodup_range.filter _
  have subset : ids.toFinset.map data.length ⊆ rareDistances A := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ht
    have inList : i ∈ ids := List.mem_toFinset.mp hi
    change i ∈ (List.range k).filter _ at inList
    obtain ⟨within,small⟩ := List.mem_filter.mp inList
    have ik : i < k := List.mem_range.mp within
    have limits : 0 < occurrences i (n*(n-1)/2) word ∧
        occurrences i (n*(n-1)/2) word ≤ n := of_decide_eq_true small
    have exactEdges := data.counts i ik
    have positive : 0 < (A.offDiag.filter (fun p => dist p.1 p.2 = data.length i)).card := by
      rw [exactEdges]
      omega
    obtain ⟨e,he⟩ := card_pos.mp positive
    obtain ⟨pair,value⟩ := mem_filter.mp he
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨e,pair,value⟩,?_⟩
    change 0 < (A.offDiag.filter _).card / 2 ∧ (A.offDiag.filter _).card / 2 ≤ A.card
    rw [exactEdges, data.size]
    omega
  have bound := card_le_card subset
  rw [card_map, List.toFinset_card_of_nodup distinct] at bound
  exact bound

end Erdos132.ExtensionCensus
#print axioms Erdos132.ExtensionCensus.frequency_transport
