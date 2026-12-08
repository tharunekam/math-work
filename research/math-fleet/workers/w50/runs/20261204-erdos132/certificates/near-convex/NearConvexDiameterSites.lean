import NearConvexTwoExceptional
import DiameterCount
import PinnedIncidences

noncomputable section
namespace Erdos132.NearConvex

open Finset
open CircleIncidence (Plane)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical RealInnerProductSpace

/-- Endpoints of all physical diameters of a specified length. -/
def diameterSites (A : Finset Plane) (D : ℝ) : Finset Plane :=
  A.filter (fun p => ∃ q∈A, dist p q=D)

/-- A diameter mate exposes its endpoint even against sites outside the diameter graph. -/
theorem diameter_site_exposed {A : Finset Plane} {D : ℝ} {p : Plane}
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (site : p∈diameterSites A D) :
    p∉convexHull ℝ (↑(A.erase p) : Set Plane) := by
  classical
  obtain ⟨_,q,hq,diam⟩ := Finset.mem_filter.mp site
  let f : Plane →ₗ[ℝ] ℝ := innerₗ Plane (p-q)
  have linear : IsLinearMap ℝ (fun v => f v) := ⟨map_add f,fun t v => map_smul f t v⟩
  have smaller : (↑(A.erase p) : Set Plane) ⊆ {v | f v<f p} := by
    intro v hv
    obtain ⟨vp,inA⟩ := Finset.mem_erase.mp hv
    have id : 2*(f p-f v)=dist p q^2-dist v q^2+dist v p^2 := by
      simp only [f,innerₗ_apply_apply,inner_sub_left,dist_eq_norm,norm_sub_sq_real,real_inner_self_eq_norm_sq]
      rw [real_inner_comm p q,real_inner_comm v q,real_inner_comm p v]
      ring
    have cap := (sq_le_sq₀ dist_nonneg (diam ▸ dist_nonneg : 0≤D)).mpr (upper v inA q hq)
    rw [diam] at id
    change f v<f p
    linarith only [id,cap,sq_pos_of_pos (dist_pos.mpr vp)]
  intro hull
  exact (lt_irrefl (f p)) ((convexHull_min smaller (convex_halfSpace_lt linear (f p))) hull)

theorem diameter_sites_extreme {A : Finset Plane} {D : ℝ}
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) : extreme (diameterSites A D) := by
  intro p hp hull
  apply diameter_site_exposed upper hp
  refine convexHull_mono ?_ hull
  intro v hv
  obtain ⟨vp,site⟩ := Finset.mem_erase.mp hv
  exact Finset.mem_erase.mpr ⟨vp,(Finset.mem_filter.mp site).1⟩

/-- Each covered site is the first endpoint of an oriented diameter. -/
theorem diameter_site_count {A : Finset Plane} {D : ℝ} (positive : 0<D) :
    (diameterSites A D).card≤2*pairMultiplicity A D := by
  classical
  let E := PinnedIncidences.edges A D
  have cover : diameterSites A D⊆E.image Prod.fst := by
    intro p hp
    obtain ⟨pa,q,qa,pq⟩ := Finset.mem_filter.mp hp
    have ne : p≠q := by
      rintro rfl
      rw [dist_self] at pq
      linarith
    exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨pa,qa,ne⟩,pq⟩,rfl⟩
  exact (Finset.card_le_card cover).trans
    ((Finset.card_image_le : (E.image Prod.fst).card≤E.card).trans_eq
      (PinnedIncidences.twice_multiplicity A D))

/-- A counterexample of either parity must have at least two diameter-free sites. -/
theorem two_rare_one_diameter_free {A : Finset Plane} {D : ℝ} (min : 5≤A.card)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D)
    (close : A.card≤(diameterSites A D).card+1) : 2≤(rareDistances A).card :=
  two_rare_almost_convex A (diameterSites A D) min (Finset.filter_subset _ _) close
    (diameter_sites_extreme upper)

/-- On an even set at least three diameter-free sites are necessary. Three
covered sites already witness multiplicity at least two for the rare diameter. -/
theorem two_rare_even_two_diameter_free {A : Finset Plane} {D : ℝ} (min : 5≤A.card)
    (even : A.card%2=0) (positive : 0<D) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D)
    (close : A.card≤(diameterSites A D).card+2) : 2≤(rareDistances A).card := by
  classical
  have count := diameter_site_count (A:=A) positive
  have multi : 2≤pairMultiplicity A D := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0<(diameterSites A D).card)
  obtain ⟨pa,q,qa,pq⟩ := Finset.mem_filter.mp hp
  have ne : p≠q := by
    rintro rfl
    rw [dist_self] at pq
    linarith
  have rare : D∈rareDistances A := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨pa,qa,ne⟩,pq⟩,
      positive,Nat.div_le_of_le_mul (DiameterArc.diameter_edges A D positive upper)⟩
  exact two_rare_even_two_outliers A (diameterSites A D) min even (Finset.filter_subset _ _)
    close (diameter_sites_extreme upper) rare (Or.inl multi)

end Erdos132.NearConvex

#print axioms Erdos132.NearConvex.diameter_site_exposed
#print axioms Erdos132.NearConvex.diameter_sites_extreme
#print axioms Erdos132.NearConvex.diameter_site_count
#print axioms Erdos132.NearConvex.two_rare_one_diameter_free
#print axioms Erdos132.NearConvex.two_rare_even_two_diameter_free
