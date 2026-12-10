import W863ProjectiveTransform

/-! The full projector action restricts to the literal transformed algebraic
set. Its arbitrary extension off the full projective space is used only on
sets of genuine projectors. -/
namespace W863ProjectiveTransform

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863FlagGeometry W863FrameAction
open Set

variable {n : ℕ}

theorem projAlg_subset_full {X : Set (HSpace n)} (hX : ProjAlg n X) : X ⊆ Full n := by
  obtain ⟨_, _, locus⟩ := hX
  intro x hx
  obtain ⟨z, hz, he, _⟩ := (locus x).mp hx
  exact ⟨z, by trivial, hz, he⟩

theorem image_subset_full (e : Coordinates n ≃ₗ[ℂ] Coordinates n) (X : Set (HSpace n)) :
    image e X ⊆ Full n := by
  rintro _ ⟨z, hz, _, eqn⟩
  exact ⟨e z, by trivial, fun he => hz (e.injective (he.trans e.map_zero.symm)), eqn⟩

noncomputable def ambient (e : Coordinates n ≃ₗ[ℂ] Coordinates n) (y : HSpace n) : HSpace n := by
  classical
  exact if h : y ∈ Full n then (act e ⟨y,h⟩).val else 0

theorem ambient_full (e : Coordinates n ≃ₗ[ℂ] Coordinates n) (y : Full n) :
    ambient e y.val = (act e y).val := dif_pos y.property

theorem ambient_projPt (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {z : Coordinates n} (hz : z ≠ 0) :
    ambient e (projPt z) = projPt (e z) := by
  let y : Full n := ⟨projPt z, ⟨z, by trivial, hz, rfl⟩⟩
  exact (ambient_full e y).trans (act_repr e y z hz rfl)

theorem ambient_symm (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {y : HSpace n} (hy : y ∈ Full n) :
    ambient e.symm (ambient e y) = y := by
  let x : Full n := ⟨y, hy⟩
  calc
    _ = ambient e.symm (act e x).val := congrArg _ (ambient_full e x)
    _ = (act e.symm (act e x)).val := ambient_full e.symm _
    _ = y := congrArg Subtype.val (symm_act e x)

theorem ambient_mem_image (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {X : Set (HSpace n)}
    (hX : X ⊆ Full n) {y : HSpace n} (hy : y ∈ X) : ambient e y ∈ image e X := by
  obtain ⟨z, _, hz, rfl⟩ := hX hy
  exact ⟨z, hz, hy, (ambient_projPt e hz).symm⟩

theorem ambient_inv_mem (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {X : Set (HSpace n)}
    {y : HSpace n} (hy : y ∈ image e X) : ambient e.symm y ∈ X := by
  rcases hy with ⟨z, hz, hin, rfl⟩
  have he : e z ≠ 0 := fun h => hz (e.injective (h.trans e.map_zero.symm))
  rw [ambient_projPt e.symm he, e.symm_apply_apply]
  exact hin

theorem continuous_ambient_restrict (e : Coordinates n ≃ₗ[ℂ] Coordinates n)
    {S : Set (HSpace n)} (hs : S ⊆ Full n) : Continuous (fun x : S => ambient e x.val) := by
  let i : S → Full n := fun x => ⟨x.val, hs x.property⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have eqn : (fun x : S => ambient e x.val) = fun x => (act e (i x)).val :=
    funext fun x => ambient_full e (i x)
  rw [eqn]
  exact continuous_subtype_val.comp ((continuous_act e).comp ci)

theorem continuousOn_ambient (e : Coordinates n ≃ₗ[ℂ] Coordinates n) :
    ContinuousOn (ambient e) (Full n) :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_ambient_restrict e Subset.rfl)

noncomputable def imageHomeo (e : Coordinates n ≃ₗ[ℂ] Coordinates n)
    {X : Set (HSpace n)} (hX : ProjAlg n X) : X ≃ₜ image e X where
  toFun x := ⟨ambient e x.val, ambient_mem_image e (projAlg_subset_full hX) x.property⟩
  invFun y := ⟨ambient e.symm y.val, ambient_inv_mem e y.property⟩
  left_inv x := Subtype.ext (ambient_symm e (projAlg_subset_full hX x.property))
  right_inv y := Subtype.ext (ambient_symm e.symm (image_subset_full e X y.property))
  continuous_toFun := (continuous_ambient_restrict e (projAlg_subset_full hX)).subtype_mk _
  continuous_invFun := (continuous_ambient_restrict e.symm (image_subset_full e X)).subtype_mk _

theorem imageHomeo_apply_val (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {X : Set (HSpace n)}
    (hX : ProjAlg n X) (x : X) : (imageHomeo e hX x).val = ambient e x.val := rfl

theorem imageHomeo_natural (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {Y X : Set (HSpace n)}
    (hY : ProjAlg n Y) (hX : ProjAlg n X) (h : Y ⊆ X) (y : Y) :
    (imageHomeo e hX ⟨y.val, h y.property⟩).val = (imageHomeo e hY y).val := rfl

/-- The action pulls back the prescribed relatively open region to an ambient
open set on projective points. -/
theorem ambient_open (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {V : Set (HSpace n)}
    (hV : IsOpen V) : ∃ V' : Set (HSpace n), IsOpen V' ∧
      ∀ y ∈ Full n, y ∈ V' ↔ ambient e y ∈ V := by
  let T : Set (Full n) := (fun x : Full n => ambient e x.val) ⁻¹' V
  have ho : IsOpen T := hV.preimage (continuous_ambient_restrict e Subset.rfl)
  obtain ⟨V', hV', heq⟩ := (isOpen_induced_iff (f := (Subtype.val : Full n → HSpace n))).mp ho
  refine ⟨V', hV', fun y hy => ?_⟩
  change (⟨y, hy⟩ : Full n) ∈ Subtype.val ⁻¹' V' ↔ (⟨y, hy⟩ : Full n) ∈ T
  rw [heq]

end W863ProjectiveTransform
