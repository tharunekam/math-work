import OmaData
import EuclideanMidpointRigidity.Basic
import Mathlib

namespace OMA.S_arxiv_2609_07551
open EuclideanMidpointRigidity
open scoped ContDiff

theorem exists_cubic_field {d : ℕ} {Ω : Set (Space d)} {F : Space d → ConnectionTensor d}
    (hF : ContDiffOn ℝ ∞ F Ω) (hs : ∀ x ∈ Ω, CubicSymmetric (F x)) :
    ∃ C : Space d → EuclideanMidpointRigidity.Cubic d,
      ContDiffOn ℝ ∞ C Ω ∧ ∀ x ∈ Ω, (C x).val = F x := by
  let D := EuclideanMidpointRigidity.cubicSubspace d
  obtain ⟨π,hπ⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (f := D.subtypeL) Subtype.val_injective
  refine ⟨fun x => π (F x), π.contDiff.comp_contDiffOn hF, ?_⟩
  intro x hx
  have hmem : F x ∈ D := by
    constructor
    · intro u v
      exact ext_inner_right ℝ fun w => (hs x hx u v w).1
    · intro u v w
      exact ((hs x hx u v w).2).trans (real_inner_comm _ _)
  exact congrArg Subtype.val (hπ (⟨F x,hmem⟩ : D))

end OMA.S_arxiv_2609_07551
