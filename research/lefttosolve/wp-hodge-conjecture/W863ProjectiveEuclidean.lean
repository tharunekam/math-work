import W863RealEquations
import W863ProjectiveRetraction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The Euclidean metric on real projector coordinates

The registered matrix space has the product topology. Splitting its complex
entries gives a real continuous linear equivalence with Euclidean space. This
transports the compact projective set and its neighborhood retraction, while
the Euclidean distance uses every real and imaginary component. -/

namespace W863ProjectiveEuclidean

open OMA.S_wp_hodge_conjecture W863RealEquations Set
open scoped BigOperators ContDiff

abbrev Index (n : ℕ) := Bool × (Fin (n+1) × Fin (n+1))
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Index n)

/-- Separate the real and imaginary coordinates of each matrix entry. -/
noncomputable def e (n : ℕ) : HSpace n ≃L[ℝ] Ambient n := by
  let coords : HSpace n ≃ₗ[ℝ] Ambient n :=
    { toFun := fun M => WithLp.toLp 2 (realCoordinates M)
      invFun := fun y i => ⟨y (false, i), y (true, i)⟩
      left_inv := by
        intro M
        funext i
        exact Complex.ext rfl rfl
      right_inv := by
        intro y
        apply PiLp.ext
        rintro ⟨flag, i⟩
        cases flag <;> rfl
      map_add' := by
        intro A B
        apply PiLp.ext
        rintro ⟨flag, i⟩
        cases flag <;> rfl
      map_smul' := by
        intro r A
        apply PiLp.ext
        rintro ⟨flag, i⟩
        cases flag
        · exact Complex.reCLM.map_smul r (A i)
        · exact Complex.imCLM.map_smul r (A i) }
  exact coords.toContinuousLinearEquiv

@[simp] theorem e_apply (n : ℕ) (A : HSpace n) (i : Index n) :
    e n A i = realCoordinates A i := rfl

@[simp] theorem e_symm_apply (n : ℕ) (y : Ambient n) (i : Fin (n+1) × Fin (n+1)) :
    (e n).symm y i = (⟨y (false, i), y (true, i)⟩ : ℂ) := rfl

theorem dist_sq (n : ℕ) (A B : HSpace n) :
    dist (e n A) (e n B) ^ 2 =
      ∑ i : Index n, (realCoordinates A i - realCoordinates B i) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, e_apply, Real.dist_eq, sq_abs]

theorem compact_image {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    IsCompact (e n '' X) :=
  (W863ProjectiveCompact.smoothProj_compact hX).image (e n).continuous

/-- A globally smooth Euclidean-space map restricts to a retraction of an
open neighborhood of the projective image. -/
theorem exists_retraction {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ F : Ambient n → Ambient n, ContDiff ℝ ∞ F ∧ (∀ y ∈ e n '' X, F y = y) ∧
      ∃ V : Set (Ambient n), IsOpen V ∧ e n '' X ⊆ V ∧ MapsTo F V (e n '' X) := by
  obtain ⟨R, smooth, fixes, U, hU, sub, maps⟩ := W863ProjectiveRetraction.exists_retraction hX
  let E := e n
  refine ⟨fun y => E (R (E.symm y)), E.contDiff.comp (smooth.comp E.symm.contDiff), ?_,
    E.symm ⁻¹' U, hU.preimage E.symm.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change E (R (E.symm (E x))) = E x
    rw [E.symm_apply_apply, fixes x hx]
  · rintro _ ⟨x, hx, rfl⟩
    change E.symm (E x) ∈ U
    simpa only [E.symm_apply_apply] using sub hx
  · intro y hy
    exact ⟨R (E.symm y), maps hy, rfl⟩

end W863ProjectiveEuclidean
