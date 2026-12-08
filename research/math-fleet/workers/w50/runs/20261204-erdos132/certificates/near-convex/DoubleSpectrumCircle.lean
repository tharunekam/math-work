import NearConvexDiameterSites
import CirclePinsAll

noncomputable section
namespace Erdos132.NearConvex
open Finset
open CircleIncidence (Plane sitesOn)
open EuclideanGeometry
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

theorem pins_all_of_double_spectrum {A B : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B ⊆ A) (circle : ∀ p ∈ B, dist p o = r)
    (many : 2 * (spectrum A).card ≤ B.card) {x : Plane} (xa : x ∈ A) (xo : x ≠ o)
    {d : ℝ} (seen : d ∈ spectrum A) : ∃ y ∈ B, x ≠ y ∧ dist x y = d := by
  classical
  have pos : 0 < (spectrum A).card := card_pos.mpr ⟨d,seen⟩
  apply Erdos132.CirclePins.pins_all sub circle xa xo _ seen
  change 2*((spectrum A).card-1) < (B.erase x).card
  by_cases xb : x ∈ B
  · have removed := card_erase_add_one xb
    omega
  · rw [erase_eq_of_notMem xb]
    omega

/-- The number of distinct distances is the threshold parameter, independent
of the ambient cardinality. -/
theorem two_rare_of_double_spectrum_circle {A B : Finset Plane} {o : Plane} {r : ℝ}
    (min : 5 ≤ A.card) (sub : B ⊆ A) (circle : ∀ p ∈ B, dist p o = r)
    (many : 2 * (spectrum A).card ≤ B.card) : 2 ≤ (rareDistances A).card := by
  classical
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have witness : dist p q ∈ spectrum A := mem_image.mpr
    ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,ne⟩,rfl⟩
  let D := (spectrum A).max' ⟨_,witness⟩
  have top : D ∈ spectrum A := max'_mem _ _
  have upper : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := by
    intro x hx y hy
    by_cases same : x = y
    · subst y
      rw [dist_self]
      exact (dist_nonneg (x:=p) (y:=q)).trans (le_max' _ _ witness)
    · exact le_max' _ _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,same⟩,rfl⟩)
  have all : A ⊆ insert o (diameterSites A D) := by
    intro x hx
    by_cases center : x = o
    · exact mem_insert.mpr (Or.inl center)
    · obtain ⟨y,hy,_,distEq⟩ := pins_all_of_double_spectrum sub circle many hx center top
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hx,y,sub hy,distEq⟩))
  exact two_rare_one_diameter_free min upper ((card_le_card all).trans (card_insert_le _ _))

end Erdos132.NearConvex
end
#print axioms Erdos132.NearConvex.two_rare_of_double_spectrum_circle
