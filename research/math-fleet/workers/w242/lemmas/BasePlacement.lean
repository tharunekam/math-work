import FacetPlacement
import Mathlib.Geometry.Euclidean.Congruence

namespace DurerFleet

open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- A map isometric on a facet preserves the three-point angles of that facet. -/
theorem facet_angle_eq {S : Set E3} (f : E3 → E2)
    (hf : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) = dist x y)
    {a b c : E3} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    EuclideanGeometry.angle (f a) (f b) (f c) = EuclideanGeometry.angle a b c := by
  have h := EuclideanGeometry.side_side_side (hf a ha b hb) (hf b hb c hc) (hf c hc a ha)
  exact EuclideanGeometry.angle_eq_of_congruent h 0 1 2

/-- Place the base triangle with its first edge on the positive horizontal axis and its
third vertex strictly to the left of this oriented edge. -/
theorem exists_base_placement (a b c : E3) (hn : ¬ Collinear ℝ ({a,b,c} : Set E3)) :
    ∃ f : E3 →ᵃ[ℝ] E2, f a = 0 ∧ f b = PiLp.single 2 (0 : Fin 2) (dist a b) ∧
      (∀ x ∈ affineSpan ℝ ({a,b,c} : Set E3), ∀ y ∈ affineSpan ℝ ({a,b,c} : Set E3),
        dist (f x) (f y) = dist x y) ∧
      0 < det (f b - f a) (f c - f a) := by
  let edge : E2 := PiLp.single 2 (0 : Fin 2) (dist a b)
  let below : E2 := PiLp.single 2 (1 : Fin 2) (-1 : ℝ)
  have hd : 0 < dist a b := dist_pos.mpr (ne₁₂_of_not_collinear hn)
  have he : dist (0 : E2) edge = dist a b := by
    simp [edge, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  have hdet : det (edge - 0) (below - 0) = -dist a b := by
    simp [edge, below, det, PiLp.single_apply]
  have hz : det (edge - 0) (below - 0) ≠ 0 := by rw [hdet]; linarith
  obtain ⟨f, ha, hb, hf, horient⟩ :=
    exists_facet_placement a b c 0 edge below hn he hz
  refine ⟨f, ha, hb, hf, ?_⟩
  rw [hb, ha]
  rw [hdet] at horient
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.mpr hd.le))) horient

end DurerFleet
