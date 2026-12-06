import W863SegreCalculus

/-! The Segre image is homeomorphic to the product, with the two partial traces
as its inverse. The argument applies to any two sets of trace-one matrices,
in particular to registered projective linear subspaces and their subsets. -/

namespace W863SegreProduct

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus

variable {a b : ℕ}

/-- The product image inside the registered ambient space. -/
def image (X : Set (HSpace a)) (Y : Set (HSpace b)) : Set (HSpace (dim a b)) :=
  {M | ∃ x ∈ X, ∃ y ∈ Y, matrixTensor x y = M}

theorem image_mono {X X' : Set (HSpace a)} {Y Y' : Set (HSpace b)}
    (hx : X ⊆ X') (hy : Y ⊆ Y') : image X Y ⊆ image X' Y' := by
  rintro _ ⟨x, hX, y, hY, rfl⟩
  exact ⟨x, hx hX, y, hy hY, rfl⟩

theorem continuous_matrixTensor :
    Continuous (fun p : HSpace a × HSpace b => matrixTensor p.1 p.2) :=
  continuous_pi fun i =>
    ((continuous_apply (((index a b).symm i.1).1, ((index a b).symm i.2).1)).comp continuous_fst).mul
      ((continuous_apply (((index a b).symm i.1).2, ((index a b).symm i.2).2)).comp continuous_snd)

theorem continuous_leftTrace : Continuous (leftTrace a b) :=
  continuous_pi fun p => continuous_finsetSum Finset.univ fun j _ =>
    continuous_apply (index a b (p.1, j), index a b (p.2, j))

theorem continuous_rightTrace : Continuous (rightTrace a b) :=
  continuous_pi fun p => continuous_finsetSum Finset.univ fun i _ =>
    continuous_apply (index a b (i, p.1), index a b (i, p.2))

variable (X : Set (HSpace a)) (Y : Set (HSpace b))

theorem traces_of_mem (hX : ∀ x ∈ X, trace x = 1) (hY : ∀ y ∈ Y, trace y = 1)
    {M : HSpace (dim a b)} (h : M ∈ image X Y) :
    leftTrace a b M ∈ X ∧ rightTrace a b M ∈ Y ∧
      matrixTensor (leftTrace a b M) (rightTrace a b M) = M := by
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  rw [leftTrace_matrixTensor _ _ (hY y hy), rightTrace_matrixTensor _ _ (hX x hx)]
  exact ⟨hx, hy, rfl⟩

/-- Partial traces give the inverse homeomorphism on the Segre image. -/
noncomputable def homeomorph (hX : ∀ x ∈ X, trace x = 1) (hY : ∀ y ∈ Y, trace y = 1) :
    (X × Y) ≃ₜ image X Y where
  toFun p := ⟨matrixTensor p.1.val p.2.val, p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩
  invFun M :=
    (⟨leftTrace a b M.val, (traces_of_mem X Y hX hY M.property).1⟩,
     ⟨rightTrace a b M.val, (traces_of_mem X Y hX hY M.property).2.1⟩)
  left_inv p := Prod.ext (Subtype.ext (leftTrace_matrixTensor _ _ (hY _ p.2.property)))
    (Subtype.ext (rightTrace_matrixTensor _ _ (hX _ p.1.property)))
  right_inv M := Subtype.ext (traces_of_mem X Y hX hY M.property).2.2
  continuous_toFun := (continuous_matrixTensor.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      (fun p => ⟨p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩)
  continuous_invFun := ((continuous_leftTrace.comp continuous_subtype_val).subtype_mk
    (fun M => (traces_of_mem X Y hX hY M.property).1)).prodMk
    ((continuous_rightTrace.comp continuous_subtype_val).subtype_mk
      (fun M => (traces_of_mem X Y hX hY M.property).2.1))

noncomputable def projectiveHomeomorph (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b)) :
    (projectivize W × projectivize V) ≃ₜ image (projectivize W) (projectivize V) :=
  homeomorph _ _ (fun x hx => trace_projectivize W ⟨x, hx⟩)
    (fun y hy => trace_projectivize V ⟨y, hy⟩)

end W863SegreProduct
