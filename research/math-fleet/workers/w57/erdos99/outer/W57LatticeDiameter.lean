import W57DisplacementCluster
import W57SharpBuckets
import Reduction.DensityBound

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.DisplacementCluster

/-- Original diameter vectors from a full-diameter subset are also original
diameter vectors of the ambient configuration. -/
theorem vectors_subset {A C : Finset ℝ²} (hC : C ⊆ A)
    (hD : diam (C : Set ℝ²) = diam (A : Set ℝ²)) : vectors C ⊆ vectors A := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hm,hne,hd⟩ := Finset.mem_filter.mp hu
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
  exact Finset.mem_image.mpr ⟨u,
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC hp,hC hq⟩,hne,hd.trans hD⟩,rfl⟩

/-- An optimizer whose diameter vectors lie on a lattice coset of covolume
at least √3/2 cannot be triangle-free once its diameter reaches 39.65.
The sites themselves need not lie on a lattice. -/
theorem diameter_lt_of_lattice_vectors {n : ℕ} {A : Finset ℝ²} {o s t : ℂ}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n)
    (hcoset : ∀ p ∈ vectors A, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hcov : Real.sqrt 3 / 2 ≤ |W57.Circumcircle.det s t|) : diam (A : Set ℝ²) < 39.65 := by
  obtain ⟨C,hC,hD,_,hcount⟩ := W57.ChordCount.exists_connected_core_with_many_diameters hA hn
  apply W57.SharpBuckets.lattice_radius_lt (vectors C) (o := o) (s := s) (t := t)
  · rw [card_vectors]
    push_cast
    linarith
  · exact fun z hz => (norm_vector hz).trans hD
  · exact fun z hz => hcoset z (vectors_subset hC hD hz)
  · exact hcov

/-- A cardinality-only cutoff for the same class of original optimizers. -/
theorem lattice_vectors_force_triangle {n : ℕ} {A : Finset ℝ²} {o s t : ℂ}
    (hn : 1574 ≤ n) (hcard : A.card = n) (hsep : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hcoset : ∀ p ∈ vectors A, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hcov : Real.sqrt 3 / 2 ≤ |W57.Circumcircle.det s t|) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
  by_contra hnot
  have hD := diameter_lt_of_lattice_vectors
    (show E99.ContactMinimal.TriangleFreeMinimizer n A from ⟨hcard,hsep,hmin,hnot⟩)
    (by omega) hcoset hcov
  have hc := E99.DensityBound.card_le_density_mul_sq A hsep.1
  rw [hcard] at hc
  have hden : Real.pi / (2 * Real.sqrt 3) ≤ 0.907 := by
    have hs : (1.732 : ℝ) ≤ Real.sqrt 3 := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)).mpr
    linarith [Real.pi_lt_d4]
  have hs : (diam (A : Set ℝ²) + 2)^2 < (41.65 : ℝ)^2 := by
    apply (sq_lt_sq₀ (by positivity) (by norm_num)).mpr
    linarith
  have hbound := mul_le_mul_of_nonneg_right hden (sq_nonneg (diam (A : Set ℝ²) + 2))
  have hn' : (1574 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

end W57.DisplacementCluster

#print axioms W57.DisplacementCluster.diameter_lt_of_lattice_vectors
#print axioms W57.DisplacementCluster.lattice_vectors_force_triangle
