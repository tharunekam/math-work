import Mathlib
import EuclideanMidpointRigidity.GeodesicBVP

/-!
A closed geodesic segment can be represented by a globally twice continuously
differentiable curve without changing its position or velocity on the segment.

The zero-boundary comparison adapts JD Jones's MIT-licensed
`actual_geodesic_is_fixed` in `EuclideanMidpointRigidity.GeodesicBVP`,
commit 4929a3c843e8b8c2905581575d9d5644694e0c79. The source file at
commit b97678969835660bbefa5c15354ee9adbbca06b2 has the same Git blob.
Copyright (c) 2026 JD Jones. The upstream MIT license accompanies the library.
-/

noncomputable section

open Set
open scoped ContDiff

namespace EuclideanMidpointRigidity

theorem exists_contDiff_representative {d : ℕ} {Ω : Set (Space d)}
    {C : Space d → Cubic d} {σ : ℝ} {γ v : ℝ → Space d}
    (hC : ContinuousOn C Ω) (hγ : Set.MapsTo γ (Set.Icc 0 1) Ω)
    (hg : IsGeodesicSegment C σ γ v) :
    ∃ η w, ContDiff ℝ 2 η ∧ (∀ t, HasDerivAt η (w t) t) ∧
      IsGeodesicSegment C σ η w ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = γ t ∧ w t = v t := by
  have hcγ : ContinuousOn γ UnitInterval :=
    fun t ht => (hg.1 t ht).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v UnitInterval :=
    fun t ht => (hg.2 t ht).continuousAt.continuousWithinAt
  have hc : Continuous (fun t : UnitInterval => C (γ t)) :=
    continuousOn_iff_continuous_domRestrict.mp (hC.comp hcγ hγ)
  have hv : Continuous (fun t : UnitInterval => v t) :=
    continuousOn_iff_continuous_domRestrict.mp hcv
  let a : AccelerationCurve d := ⟨fun t => -σ • K (C (γ t)) (v t) (v t),
    (continuous_const.smul (((continuous_subtype_val.comp hc).clm_apply hv).clm_apply hv))⟩
  let η := bvpPosition (γ 0) (γ 1) a
  let w := bvpVelocity (γ 0) (γ 1) a
  have hη (t : ℝ) : HasDerivAt η (w t) t := hasDerivAt_bvpPosition _ _ a t
  have hw (t : ℝ) : HasDerivAt w (pathExtend a t) t := hasDerivAt_bvpVelocity _ _ a t
  have hη' : deriv η = w := funext fun t => (hη t).deriv
  have hw' : deriv w = pathExtend a := funext fun t => (hw t).deriv
  have hw1 : ContDiff ℝ 1 w := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hw t).differentiableAt, hw' ▸ continuous_pathExtend a⟩
  have hη2 : ContDiff ℝ 2 η := by
    change ContDiff ℝ (1 + 1) η
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (hη t).differentiableAt, ?_, ?_⟩
    · simp
    · rwa [hη']
  have hacc (t : ℝ) (ht : t ∈ UnitInterval) :
      pathExtend a t = -σ • K (C (γ t)) (v t) (v t) := pathExtend_mem a t ht
  let xdiff := fun t => γ t - η t
  let vdiff := fun t => v t - w t
  have hx (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt xdiff (vdiff t) t :=
    (hg.1 t ht).fun_sub (hη t)
  have hzero (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt vdiff 0 t := by
    simpa only [hacc t ht, sub_self, vdiff, Pi.sub_apply] using
      (hg.2 t ht).fun_sub (hw t)
  have h₀ : xdiff 0 = 0 := by simp [xdiff, η]
  have h₁ : xdiff 1 = 0 := by simp [xdiff, η]
  have hagree (t : ℝ) (ht : t ∈ UnitInterval) : η t = γ t ∧ w t = v t := by
    have hb := dirichlet_velocity_bound xdiff vdiff (fun _ => (0 : Space d)) 0
      hx hzero (by simp) h₀ h₁ t ht
    exact ⟨(sub_eq_zero.mp (dirichlet_unique xdiff vdiff hx hzero h₀ h₁ t ht)).symm,
      (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))).symm⟩
  refine ⟨η, w, hη2, hη, ⟨fun t _ => hη t, ?_⟩, hagree⟩
  intro t ht
  rw [(hagree t ht).1, (hagree t ht).2, ← hacc t ht]
  exact hw t

end EuclideanMidpointRigidity
