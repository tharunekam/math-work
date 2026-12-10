import W863ProjectorFamily
import W863DeformedSupport

/-! Project from a disjoint linear center inside a projective linear space. The
construction recovers the projective-space projection described in AscentSB's
2026-12-03 problem note and works for every ambient linear plane. -/

namespace W863ProjectionMotion

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863PlanePresentation W863ProjectorFamily

variable {n : ℕ}

def locus (W : Submodule ℂ (Coordinates n)) (p : Module.End ℂ (Coordinates n)) :
    Set (HSpace n) := {x | ∃ z : Coordinates n, z ∈ W ∧ p z ≠ 0 ∧ projPt z = x}

theorem locus_subset (W : Submodule ℂ (Coordinates n)) (p : Module.End ℂ (Coordinates n)) :
    locus W p ⊆ projectivize W := by
  rintro x ⟨z, hw, hp, he⟩
  exact ⟨z, hw, fun eq => hp ((congrArg p eq).trans p.map_zero), he⟩

theorem projectivize_mono {A B : Submodule ℂ (Coordinates n)} (h : A ≤ B) :
    projectivize A ⊆ projectivize B := by
  rintro x ⟨z, hz, hne, he⟩
  exact ⟨z, h hz, hne, he⟩

theorem applies_ne_zero {W : Submodule ℂ (Coordinates n)} {p : Module.End ℂ (Coordinates n)}
    (x : locus W p) (z : Coordinates n) (hz : z ≠ 0) (he : projPt z = x.val) : p z ≠ 0 := by
  obtain ⟨w, _, hp, hw⟩ := x.property
  have hn : w ≠ 0 := fun eq => hp ((congrArg p eq).trans p.map_zero)
  obtain ⟨a, ha, e⟩ := (projPt_eq_iff hz hn).mp (he.trans hw.symm)
  have scaled : z = a • w := funext e
  rw [scaled, map_smul]
  exact smul_ne_zero ha hp

theorem locus_eq_diff (W : Submodule ℂ (Coordinates n)) (p : Module.End ℂ (Coordinates n)) :
    locus W p = projectivize W \ projectivize p.ker := by
  ext x
  constructor
  · rintro h
    refine ⟨locus_subset W p h, ?_⟩
    rintro ⟨z, hz, hn, he⟩
    exact applies_ne_zero (⟨x, h⟩ : locus W p) z hn he hz
  · rintro ⟨⟨z, hw, hn, he⟩, outside⟩
    exact ⟨z, hw, fun hz => outside ⟨z, hz, hn, he⟩, he⟩

noncomputable def motion (p : Module.End ℂ (Coordinates n)) (t : ℝ) :
    Module.End ℂ (Coordinates n) := p + (1 - (t : ℂ)) • (LinearMap.id - p)

theorem motion_apply (p : Module.End ℂ (Coordinates n)) (t : ℝ) (z : Coordinates n) :
    motion p t z = p z + (1 - (t : ℂ)) • (z - p z) := rfl

theorem motion_zero (p : Module.End ℂ (Coordinates n)) (z : Coordinates n) :
    motion p 0 z = z := by
  rw [motion_apply, Complex.ofReal_zero, sub_zero, one_smul]
  abel

theorem motion_one (p : Module.End ℂ (Coordinates n)) (z : Coordinates n) :
    motion p 1 z = p z := by simp [motion_apply]

theorem projected_motion (p : Module.End ℂ (Coordinates n)) (idem : ∀ z, p (p z) = p z)
    (t : ℝ) (z : Coordinates n) : p (motion p t z) = p z := by
  simp only [motion_apply, map_add, map_smul, map_sub, idem, sub_self, smul_zero, add_zero]

theorem motion_ne_zero (p : Module.End ℂ (Coordinates n)) (idem : ∀ z, p (p z) = p z)
    (t : ℝ) (z : Coordinates n) (hp : p z ≠ 0) : motion p t z ≠ 0 := by
  intro h
  exact hp ((projected_motion p idem t z).symm.trans ((congrArg p h).trans p.map_zero))

theorem motion_mem {W : Submodule ℂ (Coordinates n)} (p : Module.End ℂ (Coordinates n))
    (inside : p.range ≤ W) (t : ℝ) {z : Coordinates n} (hw : z ∈ W) :
    motion p t z ∈ W := by
  have hp : p z ∈ W := inside ⟨z, rfl⟩
  exact W.add_mem hp (W.smul_mem _ (W.sub_mem hw hp))

/-- The inclusion of the center complement in P(W) is homotopic, inside P(W),
to an explicit map factoring through the image plane. -/
theorem deformation (W : Submodule ℂ (Coordinates n)) (p : Module.End ℂ (Coordinates n))
    (idem : ∀ z, p (p z) = p z) (inside : p.range ≤ W) :
    ∃ r : C(locus W p, projectivize p.range),
      ContinuousMap.Homotopic (ContinuousMap.inclusion (locus_subset W p))
        ((ContinuousMap.inclusion (projectivize_mono inside)).comp r) := by
  let U := locus W p
  let x : unitInterval × U → projectivize W :=
    fun s => ContinuousMap.inclusion (locus_subset W p) s.2
  let F (s : unitInterval × U) := motion p (s.1 : ℝ)
  have hx : Continuous x := (ContinuousMap.inclusion (locus_subset W p)).continuous.comp continuous_snd
  have hF : Continuous (fun v : (unitInterval × U) × Coordinates n => F v.1 v.2) := by
    have hp : Continuous (fun v : (unitInterval × U) × Coordinates n => p v.2) :=
      p.continuous_of_finiteDimensional.comp continuous_snd
    have ht : Continuous (fun v : (unitInterval × U) × Coordinates n => (v.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact hp.add ((continuous_const.sub (Complex.continuous_ofReal.comp ht)).smul (continuous_snd.sub hp))
  have hne (s : unitInterval × U) (z : Coordinates n) (hz : z ≠ 0) (he : projPt z = (x s).val) :
      F s z ≠ 0 := motion_ne_zero p idem _ z (applies_ne_zero s.2 z hz he)
  have hmem (s : unitInterval × U) : project x F s ∈ projectivize W := by
    have hl := lift_spec W (x s)
    exact ⟨F s (lift W (x s)), motion_mem p inside _ hl.1, hne s _ hl.2.1 hl.2.2, rfl⟩
  let M (s : unitInterval × U) : projectivize W := ⟨project x F s, hmem s⟩
  have hM : Continuous M := (continuous_project x F hx hF hne).subtype_mk hmem
  have e0 (u : U) : M (0, u) = ContinuousMap.inclusion (locus_subset W p) u := by
    apply Subtype.ext
    change projPt (motion p 0 (lift W (x (0, u)))) = u.val
    rw [motion_zero]
    exact (lift_spec W (x (0, u))).2.2
  have e1 (u : U) : (M (1, u)).val ∈ projectivize p.range := by
    let z := lift W (x (1, u))
    have hs := lift_spec W (x (1, u))
    refine ⟨p z, ⟨z, rfl⟩, applies_ne_zero u z hs.2.1 hs.2.2, ?_⟩
    change projPt (p z) = projPt (motion p 1 z)
    rw [motion_one]
  let r : C(U, projectivize p.range) :=
    ⟨fun u => ⟨(M (1, u)).val, e1 u⟩,
      (continuous_subtype_val.comp (hM.comp (continuous_const.prodMk continuous_id))).subtype_mk e1⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.inclusion (locus_subset W p))
      ((ContinuousMap.inclusion (projectivize_mono inside)).comp r) where
    toFun := M
    continuous_toFun := hM
    map_zero_left := e0
    map_one_left := fun _ => rfl
  exact ⟨r, ⟨H⟩⟩

/-- A cycle carried by this complement has a representative on the image plane, in every degree. -/
theorem support_on_image (j : ℕ) (W : Submodule ℂ (Coordinates n)) (p : Module.End ℂ (Coordinates n))
    (idem : ∀ z, p (p z) = p z) (inside : p.range ≤ W)
    (c : Chain j (HSpace n)) (hU : ChainIn (locus W p) c) (hc : IsCycle c) :
    ∃ a : Chain j (HSpace n), ChainIn (projectivize p.range) a ∧ IsCycle a ∧
      ∃ b : Chain (j + 1) (HSpace n), ChainIn (projectivize W) b ∧ boundary j b = c - a := by
  obtain ⟨r, h⟩ := deformation W p idem inside
  exact W863DeformedSupport.representative_of_homotopy (locus_subset W p) (projectivize_mono inside)
    r h j c hU hc

end W863ProjectionMotion
