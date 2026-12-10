import W863PlaneTopology

/-! Continuous families of linear maps applied to registered projectors, using the
explicit nonzero-column charts to check continuity without choosing continuous global lifts. -/

namespace W863ProjectorFamily

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863PlanePresentation W863PlaneTopology
open Filter
open scoped Topology

variable {n : ℕ}

noncomputable def lift (W : Submodule ℂ (Coordinates n)) (x : projectivize W) :
    Coordinates n := Classical.choose x.property

theorem lift_spec (W : Submodule ℂ (Coordinates n)) (x : projectivize W) :
    lift W x ∈ W ∧ lift W x ≠ 0 ∧ projPt (lift W x) = x.val :=
  Classical.choose_spec x.property

theorem projector_smul {a : ℂ} (ha : a ≠ 0) (z : Coordinates n) :
    projPt (a • z) = projPt z := by
  by_cases hz : z = 0
  · rw [hz, smul_zero]
  · exact (projPt_eq_iff (smul_ne_zero ha hz) hz).mpr ⟨a, ha, fun _ => rfl⟩

theorem continuousAt_projector {z : Coordinates n} (hz : z ≠ 0) : ContinuousAt projPt z := by
  have den : Continuous (fun w : Coordinates n => ∑ i, w i * star (w i)) :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul (continuous_apply i).star
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div₀
    den.continuousAt (sum_mul_star_ne_zero hz)

variable {T : Type*} {W : Submodule ℂ (Coordinates n)}

noncomputable def project (x : T → projectivize W) (F : T → Module.End ℂ (Coordinates n))
    (t : T) : HSpace n := projPt (F t (lift W (x t)))

/-- Any homogeneous representative gives the same value, even when the linear map
annihilates that representative. -/
theorem project_eq (x : T → projectivize W) (F : T → Module.End ℂ (Coordinates n))
    (t : T) (z : Coordinates n) (hz : z ≠ 0) (he : projPt z = (x t).val) :
    project x F t = projPt (F t z) := by
  have hs := lift_spec W (x t)
  obtain ⟨a, ha, h⟩ := (projPt_eq_iff hs.2.1 hz).mp (hs.2.2.trans he.symm)
  have scaled : lift W (x t) = a • z := funext h
  change projPt (F t (lift W (x t))) = _
  rw [scaled, map_smul, projector_smul ha]

/-- Joint continuity on any family avoiding the kernels of its parameter-dependent maps. -/
theorem continuous_project [TopologicalSpace T] (x : T → projectivize W)
    (F : T → Module.End ℂ (Coordinates n)) (hx : Continuous x)
    (hF : Continuous (fun s : T × Coordinates n => F s.1 s.2))
    (hne : ∀ (t : T) (z : Coordinates n), z ≠ 0 → projPt z = (x t).val → F t z ≠ 0) :
    Continuous (project x F) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨j, hj⟩ := exists_chart W (x t)
  let g (s : T) := column (x s).val j
  have hg : Continuous g := continuous_pi fun i =>
    (continuous_apply (i, j)).comp (continuous_subtype_val.comp hx)
  have hmap : Continuous (fun s : T => F s (g s)) :=
    hF.comp (continuous_id.prodMk hg)
  have hn : F t (g t) ≠ 0 :=
    hne t (g t) (column_ne_zero W (x t) j hj) (projPt_column W (x t) j hj)
  have hp : ContinuousAt projPt (F t (g t)) := continuousAt_projector hn
  have hlocal : ContinuousAt (fun s => projPt (F s (g s))) t :=
    show ContinuousAt (projPt ∘ (fun s : T => F s (g s))) t from
      hp.comp (f := fun s : T => F s (g s)) hmap.continuousAt
  apply hlocal.congr
  have near : ∀ᶠ s in 𝓝 t, x s ∈ chart W j :=
    hx.continuousAt ((isOpen_chart W j).mem_nhds hj)
  exact near.mono fun s hs => (project_eq x F s _ (column_ne_zero W (x s) j hs)
    (projPt_column W (x s) j hs)).symm

end W863ProjectorFamily
