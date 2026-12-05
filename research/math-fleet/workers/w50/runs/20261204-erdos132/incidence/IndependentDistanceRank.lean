import DistanceAlgebraicDimension
import IndependentPaletteDeficit

namespace Erdos132.IndependentDistanceRank

open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.CircumcenterField (values)
open Erdos132.CircumcenterTranscendence (dimension)
open Erdos132.DistanceFieldGenerators (squares)
open Erdos132.IndependentPaletteDeficit (omitted covered)
open Erdos132.SingleDistanceCodegrees (absoluteCap)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PopularCircumcenters (popular)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A single independent palette controls both the coordinate field and
the number of length labels absent from that palette. -/
theorem choose_palette (A : Finset Plane) (two : 2 ≤ A.card) :
    ∃ B : Finset ℝ, AlgebraicIndependent ℚ ((↑) : ↥B → ℝ) ∧
      dimension A + (omitted A ((↑) : ↥B → ℝ)).card ≤ (spectrum A).card+3 := by
  classical
  obtain ⟨frame,small,contained⟩ := DistanceAlgebraicDimension.frame_field A two
  let S := frame ∪ squares A
  let F := Subfield.closure (values A : Set ℝ)
  let K := Subfield.closure (S : Set ℝ)
  obtain ⟨B,sub,ind,rank⟩ := CircumcenterTranscendence.basis_subset S
  have le : Algebra.trdeg ℚ F ≤ Algebra.trdeg ℚ K :=
    DistanceAlgebraicDimension.rank_of_containment K F contained
  have bound : dimension A ≤ B.card := by
    have z : Algebra.trdeg ℚ F ≤ (B.card : Cardinal) := le.trans_eq rank.symm
    simpa only [dimension,F,Cardinal.toNat_natCast] using Cardinal.toNat_le_toNat z (by simp)
  let D := omitted A ((↑) : ↥B → ℝ)
  have seen {d : ℝ} (hd : d∈D) : d∈spectrum A := (mem_sdiff.mp hd).1
  have exclude {d : ℝ} (hd : d∈D) : d^2∉B := by
    intro hit
    exact (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨seen hd,⟨⟨d^2,hit⟩,rfl⟩⟩)
  have image_sub : D.image (fun d => d^2) ⊆ S \ B := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_image.mpr ⟨d,seen hd,rfl⟩),exclude hd⟩
  have square_inj : Set.InjOn (fun d : ℝ => d^2) (D : Set ℝ) := by
    intro x hx y hy eq
    have xp := (CollinearRare.realized_pos (seen hx)).le
    have yp := (CollinearRare.realized_pos (seen hy)).le
    nlinarith only [eq,xp,yp]
  have inject := card_le_card image_sub
  rw [card_image_of_injOn square_inj] at inject
  have size := card_sdiff_add_card_eq_card sub
  have upper := card_union_le frame (squares A)
  change S.card ≤ frame.card+(squares A).card at upper
  have labels : (squares A).card ≤ (spectrum A).card := card_image_le
  exact ⟨B,ind,by change dimension A + D.card ≤ _; omega⟩

/-- Number of edges that cannot be contained in a tripartite Turán graph
minus the threshold case for n≤3, using natural-number subtraction. -/
def compulsoryEdges (n : ℕ) : ℕ := n.choose 2 - n^2/3

/-- A four-site Gram relation forces a quantitative deficiency in the
rank of the realized lengths, before the rare-distance mass is considered. -/
theorem spectrum_deficit (A : Finset Plane) (two : 2 ≤ A.card) :
    compulsoryEdges A.card + absoluteCap A.card * dimension A ≤
      absoluteCap A.card * ((spectrum A).card+3) := by
  obtain ⟨B,ind,budget⟩ := choose_palette A two
  have edges := IndependentPaletteDeficit.explicit_deficit A ((↑) : ↥B → ℝ) ind
  change compulsoryEdges A.card ≤ _ at edges
  have scaled := Nat.mul_le_mul_left (absoluteCap A.card) budget
  rw [Nat.mul_add] at scaled
  omega

/-- The sharpened coordinate-rank bound holds for every planar configuration
with at least two sites, with an explicit integer loss from four-clique avoidance. -/
theorem rare_deficit (A : Finset Plane) (two : 2 ≤ A.card) :
    2*compulsoryEdges A.card + 2*(absoluteCap A.card * dimension A) ≤
      absoluteCap A.card * (A.card+2*(rareDistances A).card+4) := by
  have spec := spectrum_deficit A two
  have mass := DistanceAlgebraicDimension.twice_popular A two
  have partition := card_sdiff_add_card_eq_card
    (show rareDistances A ⊆ spectrum A from filter_subset _ _)
  change (popular A).card+(rareDistances A).card=(spectrum A).card at partition
  have numerical : 2*((spectrum A).card+3) ≤ A.card+2*(rareDistances A).card+4 := by omega
  have scaled := Nat.mul_le_mul_left (absoluteCap A.card) numerical
  nlinarith only [spec,scaled]

end Erdos132.IndependentDistanceRank
#print axioms Erdos132.IndependentDistanceRank.choose_palette
#print axioms Erdos132.IndependentDistanceRank.spectrum_deficit
#print axioms Erdos132.IndependentDistanceRank.rare_deficit
