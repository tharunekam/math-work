import W863PlanePresentation
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-! The usual quotient topology on projective space agrees with the registered
subspace topology on projector matrices. The inverse is continuous because each
point has a nonzero diagonal entry and that matrix column gives a continuous
representative on its entire open chart. -/

namespace W863PlaneTopology

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863PlanePresentation

variable {n : ℕ} (W : Submodule ℂ (Coordinates n))

/-- The quotient of the subspace of nonzero vectors by scalar equivalence. -/
@[instance_reducible] noncomputable def quotientTopology : TopologicalSpace (Projectivization ℂ W) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ W)))

attribute [local instance] quotientTopology

theorem continuous_vectorProjector : Continuous (vectorProjector W) := by
  have hc (i : Fin (n + 1)) : Continuous (fun w : NonzeroVectors W => (w.val : Coordinates n) i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hden : Continuous (fun w : NonzeroVectors W =>
      ∑ i, (w.val : Coordinates n) i * star ((w.val : Coordinates n) i)) :=
    continuous_finsetSum Finset.univ fun i _ => (hc i).mul (hc i).star
  have hp : Continuous (fun w : NonzeroVectors W => projPt (w.val : Coordinates n)) := by
    apply continuous_pi
    intro ij
    exact ((hc ij.1).mul (hc ij.2).star).div₀ hden
      (fun w => sum_mul_star_ne_zero (coe_ne_zero W w))
  exact hp.subtype_mk (fun w => (vectorProjector W w).property)

theorem continuous_toProjector : Continuous (toProjector W) := by
  apply (isQuotientMap_quotient_mk' (s := projectivizationSetoid ℂ W)).continuous_iff.mpr
  exact continuous_vectorProjector W

def chart (j : Fin (n + 1)) : Set (projectivize W) := {x | x.val (j, j) ≠ 0}

theorem isOpen_chart (j : Fin (n + 1)) : IsOpen (chart W j) :=
  isOpen_ne_fun ((continuous_apply (j, j)).comp continuous_subtype_val) continuous_const

theorem continuous_chartRepresentative (j : Fin (n + 1)) :
    Continuous (fun x : chart W j => chartRepresentative W x.val j x.property) := by
  have hc : Continuous (fun x : chart W j => column x.val.val j) :=
    continuous_pi fun i =>
      (continuous_apply (i, j)).comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (hc.subtype_mk (fun x => column_mem W x.val j)).subtype_mk
    (fun x => (chartRepresentative W x.val j x.property).property)

theorem inverse_on_chart (j : Fin (n + 1)) (x : chart W j) :
    (projectorEquiv W).symm x.val = Projectivization.mk' ℂ (chartRepresentative W x.val j x.property) := by
  apply (projectorEquiv W).injective
  exact ((projectorEquiv W).apply_symm_apply x.val).trans
    (vectorProjector_chart W x.val j x.property).symm

theorem continuousOn_inverse (j : Fin (n + 1)) :
    ContinuousOn (projectorEquiv W).symm (chart W j) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (chart W j).domRestrict (projectorEquiv W).symm =
      fun x : chart W j => Projectivization.mk' ℂ (chartRepresentative W x.val j x.property) :=
    funext (inverse_on_chart W j)
  rw [he]
  exact (continuous_quotient_mk' (s := projectivizationSetoid ℂ W)).comp
    (continuous_chartRepresentative W j)

theorem continuous_inverse : Continuous (projectorEquiv W).symm := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨j, hj⟩ := exists_chart W x
  exact ((continuousOn_inverse W j) x hj).continuousAt ((isOpen_chart W j).mem_nhds hj)

/-- Ordinary projective space of W and its registered projector model are homeomorphic. -/
noncomputable def projectorHomeomorph : Projectivization ℂ W ≃ₜ projectivize W where
  toEquiv := projectorEquiv W
  continuous_toFun := continuous_toProjector W
  continuous_invFun := continuous_inverse W

end W863PlaneTopology
