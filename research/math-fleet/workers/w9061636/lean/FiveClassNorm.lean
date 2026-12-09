import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Ideal.Norm.RelNorm

open scoped nonZeroDivisors
namespace BealCM.FiveFibre
noncomputable section

attribute [local instance] FractionRing.liftAlgebra

variable (R S : Type*) [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

/-- The actual relative ideal norm preserves nonzero integral ideals. -/
def nonzeroIdealNorm : (Ideal S)⁰ →* (Ideal R)⁰ where
  toFun I := ⟨Ideal.relNorm R I.val, mem_nonZeroDivisors_iff_ne_zero.mpr
    (by
      intro zero
      exact (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
        (Ideal.relNorm_eq_bot_iff.mp zero))⟩
  map_one' := Subtype.ext (map_one (Ideal.relNorm R : Ideal S →*₀ Ideal R))
  map_mul' I J := Subtype.ext ((Ideal.relNorm R : Ideal S →*₀ Ideal R).map_mul I.val J.val)

/-- Multiplicativity and the actual norm of a principal ideal make
the integral norm independent of an ideal-class representative. -/
theorem class_norm_respects (I J : (Ideal S)⁰)
    (same : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (nonzeroIdealNorm R S I) =
      ClassGroup.mk0 (nonzeroIdealNorm R S J) := by
  obtain ⟨a, b, a_nonzero, b_nonzero, relation⟩ :=
    ClassGroup.mk0_eq_mk0_iff.mp same
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨Algebra.intNorm R S a, Algebra.intNorm R S b, ?_, ?_, ?_⟩
  · exact (Algebra.intNorm_ne_zero (A := R) (B := S)).mpr a_nonzero
  · exact (Algebra.intNorm_ne_zero (A := R) (B := S)).mpr b_nonzero
  · change Ideal.span {Algebra.intNorm R S a} * Ideal.relNorm R I.val =
      Ideal.span {Algebra.intNorm R S b} * Ideal.relNorm R J.val
    simpa only [map_mul, Ideal.relNorm_singleton] using
      congrArg (Ideal.relNorm R) relation

/-- Genuine pushforward on the ideal class groups of a finite
torsion-free extension of Dedekind domains. -/
def classNorm : ClassGroup S →* ClassGroup R := by
  classical
  let representative (D : ClassGroup S) : (Ideal S)⁰ :=
    Classical.choose (ClassGroup.mk0_surjective D)
  have represents (D : ClassGroup S) : ClassGroup.mk0 (representative D) = D :=
    Classical.choose_spec (ClassGroup.mk0_surjective D)
  let norm := (ClassGroup.mk0 : (Ideal R)⁰ →* ClassGroup R).comp (nonzeroIdealNorm R S)
  refine
    { toFun := fun D => norm (representative D)
      map_one' := ?_
      map_mul' := ?_ }
  · have equal : ClassGroup.mk0 (representative 1) = ClassGroup.mk0 (1 : (Ideal S)⁰) := by
      rw [represents, map_one]
    exact (class_norm_respects R S _ _ equal).trans norm.map_one
  · intro D E
    have equal :
        ClassGroup.mk0 (representative (D * E)) =
          ClassGroup.mk0 (representative D * representative E) := by
      rw [map_mul, represents, represents, represents]
    exact (class_norm_respects R S _ _ equal).trans
      (norm.map_mul (representative D) (representative E))

theorem classNorm_integral (I : (Ideal S)⁰) :
    classNorm R S (ClassGroup.mk0 I) = ClassGroup.mk0 (nonzeroIdealNorm R S I) :=
  class_norm_respects R S _ I (Classical.choose_spec (ClassGroup.mk0_surjective (ClassGroup.mk0 I)))

/-- Pullback followed by actual class pushforward is multiplication
by the generic degree of the finite curve extension. -/
theorem class_norm_extension (D : ClassGroup R) :
    classNorm R S (ClassGroup.extendedHom R S D) = D ^ Module.finrank R S := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  rw [ClassGroup.extendedHom_mk0, classNorm_integral, ← map_pow]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact Ideal.relNorm_algebraMap S I.val

/-- The actual class norm is invariant under automorphisms over its base. -/
theorem class_norm_integral_algEquiv (σ : S ≃ₐ[R] S) (I : (Ideal S)⁰) :
    classNorm R S (ClassGroup.mk0
      ⟨I.val.map σ.toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr
          ((Ideal.map_eq_bot_iff_of_injective σ.injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.property))⟩) =
      classNorm R S (ClassGroup.mk0 I) := by
  rw [classNorm_integral, classNorm_integral]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact Ideal.relNorm_map_algEquiv σ I.val

/-- Genuine class pushforward composes through a finite Dedekind tower. -/
theorem class_norm_tower (T : Type*) [CommRing T] [IsDedekindDomain T]
    [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.Finite S T] [Module.Finite R T]
    [Module.IsTorsionFree S T] [Module.IsTorsionFree R T]
    (D : ClassGroup T) :
    classNorm R S (classNorm S T D) = classNorm R T D := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  rw [classNorm_integral, classNorm_integral, classNorm_integral]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  exact Ideal.relNorm_relNorm R S I.val

#print axioms nonzeroIdealNorm
#print axioms class_norm_respects
#print axioms classNorm
#print axioms classNorm_integral
#print axioms class_norm_extension
#print axioms class_norm_integral_algEquiv
#print axioms class_norm_tower

end
end BealCM.FiveFibre
