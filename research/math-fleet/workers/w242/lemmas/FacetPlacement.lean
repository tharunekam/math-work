import PlanarSectors
import OMAStatements.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

namespace DurerFleet

open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture
open scoped RealInnerProductSpace

private theorem parallel_of_det_zero {u v : E2} (hu : u ≠ 0) (h : det u v = 0) :
    ∃ r : ℝ, v = r • u := by
  unfold det at h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext i
      fin_cases i <;> assumption
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i
    · change v 0 = v 1 / u 1 * u 0
      rw [h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left h1
    · change v 1 = v 1 / u 1 * u 1
      field_simp
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · change v 0 = v 0 / u 0 * u 0
      field_simp
    · change v 1 = v 0 / u 0 * u 1
      field_simp
      nlinarith

private theorem det_reflect_edge (u v : E2) :
    det u ((ℝ ∙ u).reflection v) = -det u v := by
  rw [Submodule.reflection_singleton_apply]
  simp only [det, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, two_smul, PiLp.add_apply]
  ring

/-- Choose the orientation of a planar isometry to send the third point to the desired side. -/
private theorem orient_edge_map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : W ≃ₗᵢ[ℝ] E2) (u v : W) (u' z : E2) (hu : ‖u‖ = ‖u'‖)
    (hn : ¬ ∃ r : ℝ, v = r • u) (hz : det u' z ≠ 0) :
    ∃ g : W ≃ₗᵢ[ℝ] E2, g u = u' ∧ det u' (g v) * det u' z < 0 := by
  let g := e.trans (((ℝ ∙ (e u - u'))ᗮ).reflection)
  have hgu : g u = u' := Submodule.reflection_sub ((e.norm_map u).trans hu)
  have hu0 : u' ≠ 0 := by
    intro h
    simp [h, det] at hz
  have hn0 : det u' (g v) ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := parallel_of_det_zero hu0 h
    apply hn
    exact ⟨r, g.injective (by rw [map_smul, hgu, hr])⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hn0 hz) with h | h
  · exact ⟨g, hgu, h⟩
  · refine ⟨g.trans ((ℝ ∙ u').reflection), ?_, ?_⟩
    · change (ℝ ∙ u').reflection (g u) = u'
      rw [hgu]
      exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u')
    · change det u' ((ℝ ∙ u').reflection (g v)) * det u' z < 0
      rw [det_reflect_edge, neg_mul]
      exact neg_lt_zero.mpr h

/-- Place a triangular facet isometrically across its prescribed planar hinge. -/
theorem exists_facet_placement (a b c : E3) (a' b' z : E2)
    (hn : ¬ Collinear ℝ ({a,b,c} : Set E3))
    (hd : dist a' b' = dist a b) (hz : det (b' - a') (z - a') ≠ 0) :
    ∃ f : E3 →ᵃ[ℝ] E2, f a = a' ∧ f b = b' ∧
      (∀ x ∈ affineSpan ℝ ({a,b,c} : Set E3), ∀ y ∈ affineSpan ℝ ({a,b,c} : Set E3),
        dist (f x) (f y) = dist x y) ∧
      det (b' - a') (f c - a') * det (b' - a') (z - a') < 0 := by
  classical
  let S : AffineSubspace ℝ E3 := affineSpan ℝ ({a,b,c} : Set E3)
  let W := S.direction
  have ha : a ∈ S := subset_affineSpan ℝ _ (by simp)
  have hb : b ∈ S := subset_affineSpan ℝ _ (by simp)
  have hc : c ∈ S := subset_affineSpan ℝ _ (by simp)
  let u : W := ⟨b - a, AffineSubspace.vsub_mem_direction (s := S) hb ha⟩
  let v : W := ⟨c - a, AffineSubspace.vsub_mem_direction (s := S) hc ha⟩
  have hdim : Module.finrank ℝ W = 2 := by
    have h := (affineIndependent_iff_not_collinear_set.mpr hn).finrank_vectorSpan
      (n := 2) (by decide)
    change Module.finrank ℝ (affineSpan ℝ ({a,b,c} : Set E3)).direction = 2
    rw [direction_affineSpan]
    have hrange : Set.range ![a,b,c] = ({a,b,c} : Set E3) := by
      simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    rw [← hrange]
    exact h
  let e : W ≃ₗᵢ[ℝ] E2 := ((stdOrthonormalBasis ℝ W).reindex (finCongr hdim)).repr
  have hn' : ¬ ∃ r : ℝ, v = r • u := by
    rintro ⟨r, h⟩
    have h' : c - a = r • (b - a) := congrArg Subtype.val h
    apply hn
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxa | hxb | hxc
    · exact ⟨0, by simp [hxa]⟩
    · exact ⟨1, by simp [hxb]⟩
    · refine ⟨r, ?_⟩
      rw [hxc]
      change c = r • (b - a) + a
      rw [← h']
      abel
  have hnorm : ‖u‖ = ‖b' - a'‖ := by
    change ‖b - a‖ = ‖b' - a'‖
    simpa only [← dist_eq_norm, dist_comm b a, dist_comm b' a'] using hd.symm
  obtain ⟨g, hgu, hgv⟩ := orient_edge_map e u v (b' - a') (z - a') hnorm hn' hz
  let L : E3 →ₗ[ℝ] E2 := g.toLinearEquiv.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
  have hL (w : W) : L w = g w := by
    change g (W.orthogonalProjectionOnto w) = g w
    simp only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  let f : E3 →ᵃ[ℝ] E2 := AffineMap.mk' (fun x => L (x - a) + a') L a (by
    intro x
    simp)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · change L (a - a) + a' = a'
    simp
  · change L (u : E3) + a' = b'
    rw [hL, hgu, sub_add_cancel]
  · intro x hx y hy
    let w : W := ⟨x - y, AffineSubspace.vsub_mem_direction (s := S) hx hy⟩
    change dist (L (x - a) + a') (L (y - a) + a') = dist x y
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : L (x - a) + a' - (L (y - a) + a') = L (x - y) := by
      rw [map_sub, map_sub, map_sub]
      abel
    rw [hsub]
    change ‖L (w : E3)‖ = ‖w‖
    rw [hL, g.norm_map]
  · change det (b' - a') (L (v : E3) + a' - a') * det (b' - a') (z - a') < 0
    simpa only [add_sub_cancel_right, hL] using hgv

end DurerFleet
