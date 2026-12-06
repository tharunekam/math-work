import CollinearRare
import DiameterDegree
import CircumcenterConcentration

namespace Erdos132.OneRareConcentration

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PinnedIncidences (deg)
open Erdos132.PopularCircumcenters (popular centers)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- If at most one distance is rare, at least (N-3)/2 sites have three
neighbors at a popular radius. No geometric incidence premise is required. -/
theorem one_rare (A : Finset Plane) (few : (rareDistances A).card ≤ 1) :
    A.card ≤ 2 * (centers A (popular A)).card + 3 := by
  classical
  by_cases small : A.card ≤ 1
  · omega
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have realized : dist a b ∈ spectrum A :=
    mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,distinct⟩, rfl⟩
  have nonempty : (spectrum A).Nonempty := ⟨_,realized⟩
  let D := (spectrum A).max' nonempty
  have hD : D ∈ spectrum A := max'_mem _ _
  have positive : 0 < D := (dist_pos.mpr distinct).trans_le (le_max' _ _ realized)
  have upper (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) : dist x y ≤ D := by
    by_cases same : x = y
    · simpa only [same, dist_self] using positive.le
    · exact le_max' (spectrum A) _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,same⟩,rfl⟩)
  have rare : D ∈ rareDistances A := mem_filter.mpr
    ⟨hD,Erdos132.CollinearRare.realized_pos hD,Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A D positive upper)⟩
  have contain : ({D} : Finset ℝ) ⊆ rareDistances A := singleton_subset_iff.mpr rare
  have only : rareDistances A = {D} := (eq_of_subset_of_card_le contain (by simpa using few)).symm
  have pins : centers A (rareDistances A) = A.filter (fun x => 2 < deg A x D) := by
    rw [only]
    ext x
    simp [centers]
  apply CircumcenterConcentration.one_rare A few
  rw [pins]
  exact DiameterDegree.twice_high_le_card A D upper

end Erdos132.OneRareConcentration
#print axioms Erdos132.OneRareConcentration.one_rare
