import W57GenericTranslation
import W57TriangleFreeFirstContact
import W57UnitComponentEnclosure
import W57TranslationMargin

open Set Metric
open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

private theorem cross_distance (P : ι → ℂ) (i j : ι) (t : ℂ) :
    dist t (P j-P i) = dist (P i+t) (P j) := by
  rw [dist_eq_norm, dist_eq_norm, show t-(P j-P i) = P i+t-P j by abel]

private theorem cross_start {P : ι → ℂ} {D : ℝ} (hM : TriangleFreeMaximal P D)
    (S : Finset ι) (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (c : ℂ) (hc : c ∈ crossCenters P S) : 1 < dist 0 c ∧ dist 0 c ≤ D := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_crossCenters.mp hc
  rw [cross_distance, add_zero]
  have h := hM.1 i j (fun he => hj (he ▸ hi))
  exact ⟨lt_of_le_of_ne h.1 (Ne.symm (hcut i hi j hj)), h.2⟩

/-- At a relative triangle-free maximizer, every translation that meets the upper
diameter constraints already meets all the lower separation constraints. -/
theorem triangleFree_translation_separated {P : ι → ℂ} {D : ℝ} (hM : TriangleFreeMaximal P D)
    (S : Finset ι) (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (t₀ : ℂ) (hend : ∀ c ∈ crossCenters P S, dist t₀ c ≤ D) :
    ∀ c ∈ crossCenters P S, 1 ≤ dist t₀ c := by
  classical
  have hstart := cross_start hM S hcut
  intro c hc
  by_contra! hclose
  have hn : t₀ ≠ 0 := by
    intro he
    rw [he] at hclose
    exact (hstart c hc).1.not_gt hclose
  obtain ⟨t, hnear, hu, hg⟩ := W57.GenericTranslation.exists_clean_translation_near
    hn hstart hend (sub_pos.mpr hclose)
  have ht : dist t c < 1 := by linarith only [dist_triangle t t₀ c, hnear]
  obtain ⟨s, hs⟩ := exists_first_matching_translate hM.1 S hcut t
    (fun c hc => (hu c hc).le) ⟨c, hc, ht⟩ hg
  exact hs.increases.not_ge (hM.2.2 _ hs.feasible (hs.triangle_free hM.2.1) hs.fixed_vectors)

/-- Translating one side of a component cut to identify any two opposite sites
must violate a diameter constraint, even when every allowed competitor must
remain triangle-free and preserve the old unit edge vectors. -/
theorem triangleFree_far_across_translate {P : ι → ℂ} {D : ℝ} (hM : TriangleFreeMaximal P D)
    (S : Finset ι) (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    {u w : ι} (hu : u ∈ S) (hw : w ∉ S) :
    ∃ i ∈ S, ∃ j ∉ S, D < dist (P i+(P w-P u)) (P j) := by
  classical
  by_contra! h
  let t := P w-P u
  have hend (c : ℂ) (hc : c ∈ crossCenters P S) : dist t c ≤ D := by
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_crossCenters.mp hc
    exact (cross_distance P i j t).le.trans (h i hi j hj)
  have hm := triangleFree_translation_separated hM S hcut t hend t
    (mem_crossCenters.mpr ⟨u,hu,w,hw,rfl⟩)
  rw [dist_self] at hm
  norm_num at hm

/-- The component-radius bound holds inside the triangle-free relative maximization problem. -/
theorem triangleFree_component_enclosingRadius {P : ι → ℂ} {D R b ρ : ℝ} {o c : ℂ}
    (hM : TriangleFreeMaximal P D) (S : Finset ι) (hS : S.Nonempty)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    (hρ : 0 < ρ) (hencl : ∀ i, dist (P i) o ≤ R)
    (hcomp : ∀ i ∈ S, dist (P i) c ≤ b)
    (hcover : ∀ a : ℂ, (∀ i, dist a (P i) ≤ D) → ∃ i, dist a (P i) < ρ) :
    D-R-2*ρ < b :=
  component_enclosingRadius_of_barrier S hS
    (fun _ hp _ hq => triangleFree_far_across_translate hM S hcut hp hq) hρ hencl hcomp hcover

/-- A cross displacement necessarily has another cross displacement at least
√(D²+‖c‖) away. The same witness gives the sharper bound containing its own slack. -/
theorem triangleFree_cross_margin {P : ι → ℂ} {D : ℝ} (hM : TriangleFreeMaximal P D)
    (S : Finset ι) (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    {c : ℂ} (hc : c ∈ crossCenters P S) :
    ∃ d ∈ crossCenters P S, D^2 + ‖c‖ ≤ dist c d^2 ∧
      D^2 - ‖d‖^2 ≤ (‖c‖-1) * (dist c d^2-D^2-‖c‖) := by
  have hstart (d : ℂ) (hd : d ∈ crossCenters P S) : 1 < ‖d‖ ∧ ‖d‖ ≤ D := by
    simpa only [dist_zero_left] using cross_start hM S hcut d hd
  obtain ⟨d, hd, hw⟩ := W57.TranslationMargin.exists_weighted_margin hstart
    (triangleFree_translation_separated hM S hcut) hc
  have hpos := sub_pos.mpr (hstart c hc).1
  have hu := (hstart d hd).2
  have hh : 0 ≤ D^2-‖d‖^2 := sub_nonneg.mpr
    ((sq_le_sq₀ (norm_nonneg d) ((norm_nonneg d).trans hu)).mpr hu)
  have ht := nonneg_of_mul_nonneg_right (hh.trans hw) hpos
  exact ⟨d, hd, by linarith only [ht], hw⟩

#print axioms triangleFree_cross_margin

#print axioms triangleFree_component_enclosingRadius
#print axioms triangleFree_translation_separated
#print axioms triangleFree_far_across_translate

end W57.ActiveConnectivity
