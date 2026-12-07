import CirclePhase
import OldSpokeCosines
import CircleSpokeAmbient
import PublishedCircleCenter
import SmallCardinalities
import NineTenComplete

namespace Erdos132.TwoThirdsCircle

open Finset OldSpokeCosines
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Apply the analytic order bound to actual chord matches of the normalized observer. -/
theorem physical_order {t : ℕ} (ht : 0<t) {w : ℂ} (nonzero : w≠0) (off : ‖w‖≠1)
    (many : t/2 ≤ (matches t w).card) : t≤51 := by
  apply CirclePhase.order_from_hits ht (matches t w) ‖w‖ w.arg
    (norm_pos_iff.mpr nonzero) off (Complex.neg_pi_lt_arg w).le (Complex.arg_le_pi w) _ many
  intro j hj
  obtain ⟨e,_pos,range,eq⟩ := (Finset.mem_filter.mp hj).2
  exact ⟨e,range,eq⟩

/-- Two realized distances of multiplicity at most the whole configuration size, for
every finite planar set with a circle containing strictly more than two thirds of it. -/
theorem two_rare (A B : Finset Plane) (o : Plane) (r : ℝ)
    (many : 5 ≤ A.card) (sub : B ⊆ A) (positive : 0 < r)
    (circle : ∀ y ∈ B, dist o y = r) (majority : 2*A.card < 3*B.card) :
    2 ≤ (rareDistances A).card := by
  classical
  by_cases small : A.card ≤ 8
  · exact SmallCardinalities.five_through_eight A many small
  by_cases nine : A.card=9
  · exact NineTenComplete.nine_and_ten.1 A nine
  by_cases ten : A.card=10
  · exact (NineTenComplete.nine_and_ten.2 A ten).2
  have big : 11 ≤ A.card := by omega
  by_cases centerOnly : ∀ y ∈ A, y=o ∨ dist y o=r
  · exact PublishedCircleCenter.two_rare A o r many centerOnly
  push_neg at centerOnly
  obtain ⟨p,hp,nc,far⟩ := centerOnly
  have far' : dist o p ≠ r := by simpa only [dist_comm o p] using far
  have absent : p ∉ B := fun h => far' (circle p h)
  by_contra! few
  have rare : (rareDistances A).card ≤ 1 := by omega
  obtain ⟨t,ht,lo,hi,a,ha,radius,placement,_same,nonzero,off,hits⟩ :=
    OldSpokeCosines.recovered_grid sub many majority positive circle rare hp absent nc far'
  have bound := physical_order ht nonzero off hits
  have palette := FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card < (rareDistances A).card+A.card/2 at palette
  exact CircleSpokeAmbient.no_outsider sub big majority ht (by omega) bound hi
    (chart.symm o) a ha placement (spectrum A) (by omega)
    (fun u hu v hv ne => Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,ne⟩,rfl⟩) hp
    (by simpa only [chart.apply_symm_apply] using nc)
    (by simpa only [chart.apply_symm_apply,radius] using far)

/-- The statement with the occupied circle expressed directly as a filter on A. -/
theorem two_rare_of_circle (A : Finset Plane) (o : Plane) (r : ℝ)
    (many : 5 ≤ A.card) (positive : 0 < r)
    (majority : 2*A.card < 3*(A.filter (fun y => dist o y=r)).card) :
    2 ≤ (rareDistances A).card :=
  two_rare A _ o r many (Finset.filter_subset _ _) positive
    (fun _ h => (Finset.mem_filter.mp h).2) majority

end Erdos132.TwoThirdsCircle

#print axioms Erdos132.TwoThirdsCircle.physical_order
#print axioms Erdos132.TwoThirdsCircle.two_rare
#print axioms Erdos132.TwoThirdsCircle.two_rare_of_circle
