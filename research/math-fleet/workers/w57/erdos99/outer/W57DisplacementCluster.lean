import W57ChordCount
import W57DisplacementInjective
import W57ArcBuckets
import W57LatticeGaps

/-! A universal small nonzero triangle determinant among the oriented diameter
displacements of an original triangle-free minimizer, and a lattice coset obstruction. -/

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.DisplacementCluster

noncomputable def oriented (C : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (C ×ˢ C).filter (fun u => u.1 ≠ u.2 ∧ dist u.1 u.2 = diam (C : Set ℝ²))

noncomputable def vectors (C : Finset ℝ²) : Finset ℂ :=
  (oriented C).image (fun u => Erdos99.toC (u.1 - u.2))

/-- Orienting every unordered diametral pair produces two different vectors.
One vector determines both its endpoints by strict convexity. -/
theorem card_vectors (C : Finset ℝ²) :
    (vectors C).card = 2 * (Erdos99.diamPairs C).card := by
  classical
  have h := E99.Skeleton.sum_eq_two_mul_sum_sym2 (oriented C) (Erdos99.diamPairs C)
    (fun e => by
      rw [E99.Skeleton.mem_diamPairs_iff]
      simp only [oriented, Finset.mem_filter, Finset.mem_product])
    (fun z hz => by
      obtain ⟨hp, hne, hd⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩, Ne.symm hne,
        (dist_comm _ _).trans hd⟩)
    (fun z hz => (Finset.mem_filter.mp hz).2.1) (fun _ => (1 : ℝ))
  have hcard : (oriented C).card = 2 * (Erdos99.diamPairs C).card := by
    exact_mod_cast (by simpa using h : ((oriented C).card : ℝ) = 2 * ((Erdos99.diamPairs C).card : ℝ))
  rw [vectors, ← hcard]
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp ha'.1
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp hb'.1
  obtain ⟨h₁,h₂⟩ := W57.DiameterVectors.endpoints_eq_of_displacement_eq
    hp hq hr hs ha'.2.2 (Erdos99.toC.injective he)
  exact Prod.ext h₁ h₂

theorem norm_vector {C : Finset ℝ²} {z : ℂ} (hz : z ∈ vectors C) :
    ‖z‖ = diam (C : Set ℝ²) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  rw [Erdos99.toC.norm_map, ← dist_eq_norm]
  exact (Finset.mem_filter.mp hu).2.2

/-- A triple of internal diameter vectors in an original triangle-free optimum
has positive determinant at most 2197/(2D). -/
theorem small_determinant {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n)
    (hD : 2 ≤ diam (A : Set ℝ²)) :
    ∃ C ⊆ A, diam (C : Set ℝ²) = diam (A : Set ℝ²) ∧
      (Erdos99.contactGraph C).Connected ∧
      ∃ x ∈ vectors C, ∃ y ∈ vectors C, ∃ z ∈ vectors C,
        0 < |W57.Circumcircle.det (y - x) (z - x)| ∧
        2 * diam (A : Set ℝ²) * |W57.Circumcircle.det (y - x) (z - x)| < 2197 := by
  obtain ⟨C,hCA,hdiam,hconn,hcount⟩ :=
    W57.ChordCount.exists_connected_core_with_many_diameters hA hn
  have hc : 2 * diam (A : Set ℝ²) ≤ ((vectors C).card : ℝ) := by
    rw [card_vectors]
    push_cast
    linarith
  have hv : ∀ z ∈ vectors C, ‖z‖ = diam (A : Set ℝ²) :=
    fun z hz => (norm_vector hz).trans hdiam
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,h₁,h₂,h₃⟩ :=
    W57.ArcBuckets.exists_close_triple (vectors C) hD hc hv
  have hyx := (hv y hy).trans (hv x hx).symm
  have hzx := (hv z hz).trans (hv x hx).symm
  refine ⟨C,hCA,hdiam,hconn,x,hx,y,hy,z,hz,
    W57.Circumcircle.abs_det_pos hyx hzx hxy hyz hxz.symm,?_⟩
  rw [← hv x hx, W57.Circumcircle.chord_product hyx hzx, dist_comm z x]
  have hxypos := dist_pos.mpr hxy
  have hyzpos := dist_pos.mpr hyz
  have hprod : dist x y * dist y z < 13 * (13 : ℝ) :=
    mul_lt_mul_of_pos_right h₁ hyzpos |>.trans (mul_lt_mul_of_pos_left h₃ (by norm_num))
  calc
    _ < (13 * (13 : ℝ)) * 13 := by
      exact (mul_lt_mul_of_pos_right hprod (dist_pos.mpr hxz)).trans
        (mul_lt_mul_of_pos_left h₂ (by norm_num))
    _ = _ := by norm_num

end W57.DisplacementCluster

#print axioms W57.DisplacementCluster.card_vectors
#print axioms W57.DisplacementCluster.small_determinant
