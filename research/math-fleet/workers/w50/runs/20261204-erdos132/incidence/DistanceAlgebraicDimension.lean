import DistanceSpectrumDimension
import TwoAnchorAlgebraic
import Mathlib.Algebra.Algebra.Rat

namespace Erdos132.DistanceAlgebraicDimension

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.CircumcenterField (locus values)
open Erdos132.DistanceFieldGenerators (squares square_mem contains_values)
open Erdos132.CircumcenterTranscendence (dimension)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PopularCircumcenters (centers popular)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Coordinates in a relative algebraic closure contribute no additional
transcendence degree over the field defining that closure. -/
theorem rank_of_containment (K F : Subfield ℝ)
    (sub : F ≤ (algebraicClosure K ℝ).toSubfield) : Algebra.trdeg ℚ F ≤ Algebra.trdeg ℚ K := by
  let L := algebraicClosure K ℝ
  let incl : F →+* L := Subfield.inclusion sub
  let f : F →ₐ[ℚ] L := { incl with commutes' := incl.map_rat_algebraMap }
  have tower : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun q =>
    ((algebraMap K L).map_rat_algebraMap q).symm)
  letI := tower
  have extension : Algebra.trdeg K L = 0 := trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic K L)
  have ranks : Algebra.trdeg ℚ K + Algebra.trdeg K L = Algebra.trdeg ℚ L := trdeg_add_eq ℚ K
  rw [extension,add_zero] at ranks
  calc
    Algebra.trdeg ℚ F ≤ Algebra.trdeg ℚ L := trdeg_le_of_injective f f.injective
    _ = Algebra.trdeg ℚ K := ranks.symm

theorem algebraic_rank (s : Finset ℝ) (F : Subfield ℝ)
    (sub : F ≤ (algebraicClosure (Subfield.closure (s : Set ℝ)) ℝ).toSubfield) :
    Algebra.trdeg ℚ F ≤ (s.card : Cardinal) :=
  (rank_of_containment _ _ sub).trans (CircumcenterTranscendence.finite_generators s)

/-- Any configuration with at least two sites has a three-coordinate frame.
Adjoining that frame to the squared distance values contains every Cartesian
coordinate in its relative algebraic closure. -/
theorem frame_field (A : Finset Plane) (two : 2 ≤ A.card) :
    ∃ frame : Finset ℝ, frame.card ≤ 3 ∧
      Subfield.closure (values A : Set ℝ) ≤
        (algebraicClosure (Subfield.closure (↑(frame ∪ squares A) : Set ℝ)) ℝ).toSubfield := by
  classical
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (by omega : 1 < A.card)
  let frame : Finset ℝ := {a 0,a 1,b 0}
  let S := frame ∪ squares A
  let K := Subfield.closure (S : Set ℝ)
  let L := algebraicClosure K ℝ
  have anchor (z : ℝ) (hz : z ∈ frame) : z ∈ K := Subfield.subset_closure (mem_union_left _ hz)
  have lens : (squares A : Set ℝ) ⊆ K := fun z hz => Subfield.subset_closure (mem_union_right _ hz)
  have site (x : Plane) (hx : x ∈ A) : x ∈ locus L.toSubfield :=
    TwoAnchorAlgebraic.site K a b x ab (anchor _ (by simp [frame])) (anchor _ (by simp [frame]))
      (anchor _ (by simp [frame])) (square_mem ha hb K lens) (square_mem ha hx K lens) (square_mem hb hx K lens)
  have contained : Subfield.closure (values A : Set ℝ) ≤ L.toSubfield :=
    Subfield.closure_le.mpr (contains_values site)
  exact ⟨frame,card_le_three,contained⟩

theorem rank_le_spectrum (A : Finset Plane) : dimension A ≤ (spectrum A).card+3 := by
  classical
  by_cases small : A.card ≤ 1
  · have loss := CircumcenterTranscendence.dimension_loss A
    omega
  obtain ⟨frame,frame_size,contained⟩ := frame_field A (by omega)
  let S := frame ∪ squares A
  have r := algebraic_rank S (Subfield.closure (values A : Set ℝ)) contained
  have t : dimension A ≤ S.card := by
    simpa only [dimension,Cardinal.toNat_natCast] using Cardinal.toNat_le_toNat r (by simp)
  have sum := card_union_le frame (squares A)
  have cnt : (squares A).card ≤ (spectrum A).card := card_image_le
  change dimension A ≤ (frame ∪ squares A).card at t
  omega

theorem twice_popular (A : Finset Plane) (two : 2 ≤ A.card) :
    2*(popular A).card+2 ≤ A.card := by
  let k := (centers A (popular A)).card
  have h := PopularCircumcenters.popular_incidence A (popular A) (fun _ h => h)
  change 2*(k+1)*(popular A).card ≤ k*(A.card-1) at h
  by_cases zero : (popular A).card = 0
  · omega
  by_contra! more
  have gap : A.card-1 ≤ 2*(popular A).card := by omega
  have bound := Nat.mul_le_mul_left k gap
  have positive : 0 < (popular A).card := Nat.pos_of_ne_zero zero
  nlinarith only [positive,h,bound]

/-- At most n/2+R+2 independent real scalar coordinates are possible
in any configuration of n≥2 sites having R rare distances. -/
theorem dimension_bound (A : Finset Plane) (two : 2 ≤ A.card) :
    2*dimension A ≤ A.card+2*(rareDistances A).card+4 := by
  have pop := twice_popular A two
  have rank := rank_le_spectrum A
  have partition := card_sdiff_add_card_eq_card
    (show rareDistances A ⊆ spectrum A from filter_subset _ _)
  change (popular A).card+(rareDistances A).card=(spectrum A).card at partition
  omega

theorem many (m : ℕ) (A : Finset Plane) (two : 2 ≤ A.card)
    (high : A.card+2*m+4 ≤ 2*dimension A) : m ≤ (rareDistances A).card := by
  have result := dimension_bound A two
  omega

theorem two_rare (A : Finset Plane) (two : 2 ≤ A.card)
    (high : A.card+6 < 2*dimension A) : 2 ≤ (rareDistances A).card := by
  have result := dimension_bound A two
  omega

end Erdos132.DistanceAlgebraicDimension
#print axioms Erdos132.DistanceAlgebraicDimension.algebraic_rank
#print axioms Erdos132.DistanceAlgebraicDimension.rank_le_spectrum
#print axioms Erdos132.DistanceAlgebraicDimension.twice_popular
#print axioms Erdos132.DistanceAlgebraicDimension.dimension_bound
#print axioms Erdos132.DistanceAlgebraicDimension.many
#print axioms Erdos132.DistanceAlgebraicDimension.two_rare
#print axioms Erdos132.DistanceAlgebraicDimension.rank_of_containment
#print axioms Erdos132.DistanceAlgebraicDimension.frame_field
