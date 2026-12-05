import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Finiteness.Bilinear

open scoped TensorProduct

namespace ProfiniteDomain.PointBounds

/-- A finite algebra which is a domain after geometric base change has degree one. -/
theorem finrank_one_of_geometrically_integral_finite
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]
    [IsDomain (AlgebraicClosure k ⊗[k] A)] : Module.finrank k A = 1 := by
  rw [← Module.finrank_baseChange (R := AlgebraicClosure k)]
  apply Module.finrank_of_bijective_algebraMap
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- A zero-dimensional geometrically integral affine variety is the base point,
even before extension to an algebraic closure. -/
noncomputable def zeroDimensionalGeometricPointEquiv
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (hdim : Ring.KrullDimLE 0 A) [IsDomain (AlgebraicClosure k ⊗[k] A)] :
    k ≃ₐ[k] A := by
  letI : Module.Finite k A := (Module.finite_iff_krullDimLE_zero k A).mpr hdim
  exact AlgEquiv.ofBijective (Algebra.ofId k A)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (finrank_one_of_geometrically_integral_finite k A))

/-- The point count in relative dimension zero is exactly one over every
extension field. Its normalized error is consequently zero at every size. -/
theorem natCard_points_of_geometrically_integral_dim_zero
    (k A F : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (hdim : Ring.KrullDimLE 0 A) [IsDomain (AlgebraicClosure k ⊗[k] A)]
    [Field F] [Algebra k F] : Nat.card (A →ₐ[k] F) = 1 := by
  let e := zeroDimensionalGeometricPointEquiv k A hdim
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun f g => ?_⟩, ⟨(Algebra.ofId k F).comp e.symm.toAlgHom⟩⟩
  ext x
  obtain ⟨a, rfl⟩ := e.surjective x
  change f (e a) = g (e a)
  rw [show e a = algebraMap k A a by simpa using e.commutes a, f.commutes, g.commutes]

/-- Over a finite field, the count on a zero-dimensional integral affine scheme
is exactly periodic in the extension degree, including extensions with no points. -/
theorem natCard_points_of_domain_dim_zero
    (k A F : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : Ring.KrullDimLE 0 A) [Field F] [Finite F]
    [Algebra k F] : Nat.card (A →ₐ[k] F) =
      if Module.finrank k A ∣ Module.finrank k F then Module.finrank k A else 0 := by
  classical
  letI : Ring.KrullDimLE 0 A := hdim
  letI : Field A := (Ring.KrullDimLE.isField_of_isDomain (R := A)).toField
  by_cases h : Module.finrank k A ∣ Module.finrank k F
  · rw [if_pos h]
    exact FiniteField.natCard_algHom_of_finrank_dvd h
  · rw [if_neg h]
    letI : IsEmpty (A →ₐ[k] F) :=
      ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact Nat.card_of_isEmpty

end ProfiniteDomain.PointBounds
