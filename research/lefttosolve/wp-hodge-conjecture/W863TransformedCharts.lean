import W863ProjectiveTransform
import W863TransformHomeomorph
import W863SegreDifferential
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Invertible homogeneous-coordinate transformations preserve the registered
projective charts. A nonzero diagonal entry gives a fixed column representative
near each point, so the inverse coordinate transformation has a differentiable
ambient expression on that neighborhood. -/
namespace W863ProjectiveTransform

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863PlanePresentation
open W863FlagGeometry W863FrameAction W863SegreDifferential
open Set Filter
open scoped Topology

variable {n d : ℕ}

private theorem preserves_nonzero (e : Coordinates n ≃ₗ[ℂ] Coordinates n)
    {z : Coordinates n} (hz : z ≠ 0) : e z ≠ 0 :=
  fun h => hz (e.injective (h.trans e.map_zero.symm))

private noncomputable def continuousLinear (e : Coordinates n ≃ₗ[ℂ] Coordinates n) :
    Coordinates n →L[ℂ] Coordinates n :=
  ⟨e.toLinearMap, e.toLinearMap.continuous_of_finiteDimensional⟩

noncomputable def columnAction (e : Coordinates n ≃ₗ[ℂ] Coordinates n)
    (i : Fin (n+1)) (y : HSpace n) : HSpace n := projPt (e (column y i))

theorem columnAction_eq_ambient (e : Coordinates n ≃ₗ[ℂ] Coordinates n)
    (i : Fin (n+1)) {y : HSpace n} (hy : y ∈ Full n) (hi : y (i,i) ≠ 0) :
    columnAction e i y = ambient e y := by
  let x : Full n := ⟨y, hy⟩
  exact (act_repr e x _ (column_ne_zero ⊤ x i hi) (projPt_column ⊤ x i hi)).symm.trans
    (ambient_full e x).symm

theorem differentiableAt_columnAction (e : Coordinates n ≃ₗ[ℂ] Coordinates n)
    (i : Fin (n+1)) {y : HSpace n} (hy : y ∈ Full n) (hi : y (i,i) ≠ 0) :
    DifferentiableAt ℝ (columnAction e i) y := by
  let x : Full n := ⟨y, hy⟩
  have hc : DifferentiableAt ℝ (fun v : HSpace n => column v i) y :=
    differentiableAt_pi.mpr fun j => differentiableAt_apply (j,i) y
  have he : DifferentiableAt ℝ (fun v : Coordinates n => e v) (column y i) :=
    (continuousLinear e).differentiableAt.restrictScalars ℝ
  exact (differentiableAt_projector _ (preserves_nonzero e (column_ne_zero ⊤ x i hi))).comp y
    (he.comp y hc)

/-- The old immersion is locally the new immersion followed by a column
formula for the inverse. Differentiating this identity reflects injectivity. -/
theorem injective_transformed_fderiv (e : Coordinates n ≃ₗ[ℂ] Coordinates n)
    {X : Set (HSpace n)} {U : Set (HChartSpace d)} {g : HChartSpace d → Coordinates n}
    (lift : HolLiftInto X U g) (u : HChartSpace d) (hu : u ∈ U)
    (inj : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)) :
    Function.Injective (fderiv ℝ (fun t => projPt (e (g t))) u) := by
  let f : HChartSpace d → HSpace n := fun t => projPt (e (g t))
  let p : HChartSpace d → HSpace n := fun t => projPt (g t)
  have nz (t : HChartSpace d) (ht : t ∈ U) := preserves_nonzero e (lift.2.2 t ht).1
  have full (t : HChartSpace d) (ht : t ∈ U) : f t ∈ Full n :=
    ⟨e (g t), by trivial, nz t ht, rfl⟩
  have dg : DifferentiableAt ℂ g u := (lift.2.1 u hu).differentiableAt (lift.1.mem_nhds hu)
  have de : DifferentiableAt ℂ (fun t => e (g t)) u := (continuousLinear e).differentiableAt.comp u dg
  have df : DifferentiableAt ℝ f u := by
    change DifferentiableAt ℝ (fun t => projPt (e (g t))) u
    exact (differentiableAt_projector (e (g u)) (nz u hu)).comp u (de.restrictScalars ℝ)
  let y : Full n := ⟨f u, full u hu⟩
  obtain ⟨i, hi⟩ := exists_chart ⊤ y
  have ho : IsOpen {v : HSpace n | v (i,i) ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_apply (i,i))
  have near : ∀ᶠ t in 𝓝 u, f t (i,i) ≠ 0 := df.continuousAt (ho.mem_nhds hi)
  have same : (columnAction e.symm i ∘ f) =ᶠ[𝓝 u] p := by
    filter_upwards [lift.1.mem_nhds hu, near] with t ht hdiag
    change columnAction e.symm i (f t) = projPt (g t)
    rw [columnAction_eq_ambient e.symm i (full t ht) hdiag]
    exact (ambient_projPt e.symm (nz t ht)).trans (congrArg projPt (e.symm_apply_apply (g t)))
  have deriv : fderiv ℝ p u =
      (fderiv ℝ (columnAction e.symm i) (f u)).comp (fderiv ℝ f u) :=
    same.fderiv_eq.symm.trans (fderiv_comp u (differentiableAt_columnAction e.symm i (full u hu) hi) df)
  intro a b eqn
  apply inj
  change fderiv ℝ p u a = fderiv ℝ p u b
  rw [deriv]
  exact congrArg (fun v => fderiv ℝ (columnAction e.symm i) (f u) v) eqn

theorem ambient_image_eq (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {X : Set (HSpace n)}
    (hX : X ⊆ Full n) : ambient e '' X = image e X := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ambient_mem_image e hX hx
  · intro hy
    exact ⟨ambient e.symm y, ambient_inv_mem e hy, ambient_symm e.symm (image_subset_full e X hy)⟩

/-- Smoothness in the registered projector model is invariant under every
invertible complex homogeneous-coordinate change of the ambient space. -/
theorem smoothProj_image (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {X : Set (HSpace n)}
    (hX : SmoothProj n d X) : SmoothProj n d (image e X) := by
  obtain ⟨alg, conn, charts⟩ := hX
  have fullX := projAlg_subset_full alg
  have connected := conn.image (ambient e) ((continuousOn_ambient e).mono fullX)
  rw [ambient_image_eq e fullX] at connected
  refine ⟨projAlg_image e alg, connected, ?_⟩
  intro y hy
  have fy := image_subset_full e X hy
  obtain ⟨U, V, g, h, lift, hV, hxV, old, hc, left, inj⟩ :=
    charts (ambient e.symm y) (ambient_inv_mem e hy)
  obtain ⟨V', hV', window⟩ := ambient_open e.symm hV
  have newmem (t : HChartSpace d) (ht : t ∈ U) : projPt (e (g t)) ∈ image e X :=
    ⟨g t, (lift.2.2 t ht).1, (lift.2.2 t ht).2, rfl⟩
  have undo (t : HChartSpace d) (ht : t ∈ U) :
      ambient e.symm (projPt (e (g t))) = projPt (g t) :=
    (ambient_projPt e.symm (preserves_nonzero e (lift.2.2 t ht).1)).trans
      (congrArg projPt (e.symm_apply_apply (g t)))
  refine ⟨U, V', fun t => e (g t), h ∘ ambient e.symm, ?_, hV',
    (window y fy).mpr hxV, ?_, ?_, ?_, ?_⟩
  · refine ⟨lift.1, ?_, fun t ht => ⟨preserves_nonzero e (lift.2.2 t ht).1, newmem t ht⟩⟩
    intro t ht
    exact ((continuousLinear e).differentiableAt.comp t
      ((lift.2.1 t ht).differentiableAt (lift.1.mem_nhds ht))).differentiableWithinAt
  · ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      have member : projPt (g t) ∈ X ∩ V := by
        rw [← old]
        exact ⟨t, ht, rfl⟩
      refine ⟨newmem t ht, (window _ (image_subset_full e X (newmem t ht))).mpr ?_⟩
      rw [undo t ht]
      exact member.2
    · rintro ⟨hin, hv⟩
      have member : ambient e.symm v ∈ X ∩ V :=
        ⟨ambient_inv_mem e hin, (window v (image_subset_full e X hin)).mp hv⟩
      rw [← old] at member
      obtain ⟨t, ht, eqn⟩ := member
      refine ⟨t, ht, ?_⟩
      calc
        projPt (e (g t)) = ambient e (projPt (g t)) := (ambient_projPt e (lift.2.2 t ht).1).symm
        _ = ambient e (ambient e.symm v) := congrArg (ambient e) eqn
        _ = v := ambient_symm e.symm (image_subset_full e X hin)
  · apply hc.comp ((continuousOn_ambient e.symm).mono (fun v hv => image_subset_full e X hv.1))
    intro v hv
    exact ⟨ambient_inv_mem e hv.1, (window v (image_subset_full e X hv.1)).mp hv.2⟩
  · intro t ht
    change h (ambient e.symm (projPt (e (g t)))) = t
    rw [undo t ht]
    exact left t ht
  · exact fun t ht => injective_transformed_fderiv e lift t ht (inj t ht)

end W863ProjectiveTransform
