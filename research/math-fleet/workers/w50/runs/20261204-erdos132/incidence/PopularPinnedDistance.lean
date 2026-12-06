import PinnedIncidences
import CollinearRare

namespace Erdos132.PopularPinnedDistance

open Finset Erdos132.CollinearRare
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PinnedIncidences (neighbors deg edges)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- Below the half-cardinality threshold at least one site has three
distinct neighbors at the same distance. -/
theorem three_neighbors (A : Finset Plane) (few : (rareDistances A).card<A.card/2) :
    ∃ x ∈ A, ∃ d : ℝ, 2 < (neighbors A x d).card := by
  classical
  by_contra! small
  have degrees (x : Plane) (hx : x∈A) (d : ℝ) : deg A x d ≤ 2 := small x hx d
  have bounded (d : ℝ) : pairMultiplicity A d ≤ A.card := by
    have h : 2*pairMultiplicity A d ≤ A.card*2 := calc
      _ = (edges A d).card := (PinnedIncidences.twice_multiplicity A d).symm
      _ = ∑ x ∈ A, deg A x d := (PinnedIncidences.column A d).symm
      _ ≤ ∑ _x ∈ A, 2 := sum_le_sum (fun x hx => degrees x hx d)
      _ = _ := by simp
    omega
  have all : spectrum A ⊆ rareDistances A := fun d hd =>
    mem_filter.mpr ⟨hd,realized_pos hd,bounded d⟩
  obtain hA | inhabited := A.eq_empty_or_nonempty
  · simp [hA] at few
  obtain ⟨x,hx⟩ := inhabited
  have total : A.card-1 ≤ (spectrum A).card*2 := calc
    _ = ∑ d ∈ spectrum A, deg A x d := (PinnedIncidences.row A hx).symm
    _ ≤ ∑ _d ∈ spectrum A, 2 := sum_le_sum (fun d _ => degrees x hx d)
    _ = _ := by simp
  have count := Finset.card_le_card all
  omega

end Erdos132.PopularPinnedDistance

#print axioms Erdos132.PopularPinnedDistance.three_neighbors
