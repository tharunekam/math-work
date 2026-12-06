import W863SegreConnected

/-! The ordered quadratic Veronese map in the registered Hermitian projector
model is the diagonal Segre map. Either partial trace recovers the original
projective point. Restricting to subsets commutes with this identification. -/
namespace W863Veronese

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863FlagGeometry W863SegreCalculus

variable {n : ℕ}

def image (X : Set (HSpace n)) : Set (HSpace (dim n n)) :=
  (fun x : HSpace n => matrixTensor x x) '' X

abbrev plane (W : Submodule ℂ (Coordinates n)) : Set (HSpace (dim n n)) :=
  image (projectivize W)

abbrev variety (n : ℕ) : Set (HSpace (dim n n)) := image (Full n)

theorem image_mono {X Y : Set (HSpace n)} (sub : X ⊆ Y) : image X ⊆ image Y :=
  Set.image_mono sub

theorem mem_image_projectivize (W : Submodule ℂ (Coordinates n)) (M : HSpace (dim n n)) :
    M ∈ image (projectivize W) ↔
      ∃ z : Coordinates n, z ∈ W ∧ z ≠ 0 ∧ projPt (tensor z z) = M := by
  constructor
  · rintro ⟨x, ⟨z, hz, hn, rfl⟩, eqn⟩
    exact ⟨z,hz,hn,(projPt_tensor z z).trans eqn⟩
  · rintro ⟨z, hz, hn, eqn⟩
    exact ⟨projPt z, ⟨z,hz,hn,rfl⟩, (projPt_tensor z z).symm.trans eqn⟩

theorem continuous_square : Continuous (fun x : HSpace n => matrixTensor x x) :=
  W863SegreProduct.continuous_matrixTensor.comp (continuous_id.prodMk continuous_id)

theorem trace_mem (X : Set (HSpace n)) (ht : ∀ x ∈ X, trace x = 1)
    {M : HSpace (dim n n)} (hM : M ∈ image X) :
    leftTrace n n M ∈ X ∧ matrixTensor (leftTrace n n M) (leftTrace n n M) = M := by
  obtain ⟨x,hx,rfl⟩ := hM
  rw [leftTrace_matrixTensor x x (ht x hx)]
  exact ⟨hx,rfl⟩

noncomputable def homeomorph (X : Set (HSpace n)) (ht : ∀ x ∈ X, trace x = 1) :
    X ≃ₜ image X where
  toFun x := ⟨matrixTensor x.val x.val, x.val,x.property,rfl⟩
  invFun M := ⟨leftTrace n n M.val, (trace_mem X ht M.property).1⟩
  left_inv x := Subtype.ext (leftTrace_matrixTensor x.val x.val (ht x.val x.property))
  right_inv M := Subtype.ext (trace_mem X ht M.property).2
  continuous_toFun := (continuous_square.comp continuous_subtype_val).subtype_mk
    (fun x => ⟨x.val,x.property,rfl⟩)
  continuous_invFun := (W863SegreProduct.continuous_leftTrace.comp continuous_subtype_val).subtype_mk
    (fun M => (trace_mem X ht M.property).1)

theorem homeomorph_apply_val (X : Set (HSpace n)) (ht : ∀ x ∈ X, trace x = 1) (x : X) :
    (homeomorph X ht x).val = matrixTensor x.val x.val := rfl

theorem homeomorph_natural {X Y : Set (HSpace n)} (htX : ∀ x ∈ X, trace x = 1)
    (htY : ∀ y ∈ Y, trace y = 1) (h : X ⊆ Y) (x : X) :
    homeomorph Y htY (Set.inclusion h x) =
      Set.inclusion (image_mono h) (homeomorph X htX x) := rfl

noncomputable def projectiveHomeomorph (W : Submodule ℂ (Coordinates n)) :
    projectivize W ≃ₜ plane W :=
  homeomorph _ (fun x hx => trace_projectivize W ⟨x,hx⟩)

noncomputable abbrev fullHomeomorph (n : ℕ) : Full n ≃ₜ variety n :=
  projectiveHomeomorph ⊤

theorem isPathConnected_variety (n : ℕ) : IsPathConnected (variety n) :=
  (W863SegreConnected.isPathConnected_full n).image continuous_square

end W863Veronese
