import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic

open scoped nonZeroDivisors
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- Multiplying two nonzero ideals by nonzero principal ideals gives
the same actual ideal class whenever the resulting ideals agree. -/
theorem class_eq_of_principal_scaling {D : Type*}
    [CommRing D] [IsDedekindDomain D]
    (I J : (Ideal D)⁰) (a b : D) (a_nonzero : a ≠ 0) (b_nonzero : b ≠ 0)
    (relation : (I : Ideal D) * Ideal.span {a} =
      (J : Ideal D) * Ideal.span {b}) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  have principal_nonzero (x : D) (nonzero : x ≠ 0) : Ideal.span {x} ≠ ⊥ := by
    intro zero
    have member : x ∈ Ideal.span ({x} : Set D) := Ideal.subset_span rfl
    rw [zero] at member
    exact nonzero member
  let A : (Ideal D)⁰ := ⟨Ideal.span {a},
    mem_nonZeroDivisors_iff_ne_zero.mpr (principal_nonzero a a_nonzero)⟩
  let B : (Ideal D)⁰ := ⟨Ideal.span {b},
    mem_nonZeroDivisors_iff_ne_zero.mpr (principal_nonzero b b_nonzero)⟩
  have classA : ClassGroup.mk0 A = 1 :=
    (ClassGroup.mk0_eq_one_iff A.property).mpr inferInstance
  have classB : ClassGroup.mk0 B = 1 :=
    (ClassGroup.mk0_eq_one_iff B.property).mpr inferInstance
  have product : I * A = J * B := Subtype.ext relation
  simpa only [map_mul, classA, classB, mul_one] using
    congrArg ClassGroup.mk0 product

/-- The order of an actual ideal class is preserved by explicit
nonzero principal scaling witnesses. -/
theorem principal_power_of_principal_scaling {D : Type*}
    [CommRing D] [IsDedekindDomain D]
    (I J : Ideal D) (I_nonzero : I ≠ ⊥) (J_nonzero : J ≠ ⊥)
    (a b : D) (a_nonzero : a ≠ 0) (b_nonzero : b ≠ 0)
    (relation : I * Ideal.span {a} = J * Ideal.span {b})
    (m : ℕ) (principal : (I ^ m).IsPrincipal) :
    (J ^ m).IsPrincipal := by
  let I' : (Ideal D)⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr I_nonzero⟩
  let J' : (Ideal D)⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr J_nonzero⟩
  have classes := class_eq_of_principal_scaling I' J' a b a_nonzero b_nonzero relation
  apply (ClassGroup.mk0_eq_one_iff (J' ^ m).property).mp
  rw [map_pow, ← classes, ← map_pow]
  exact (ClassGroup.mk0_eq_one_iff (I' ^ m).property).mpr principal

/-- The same principal-power transport holds after any faithful ring
map into a Dedekind domain, including the actual ordinate localization. -/
theorem mapped_power_of_principal_scaling {D S : Type*}
    [CommRing D] [CommRing S] [IsDedekindDomain S]
    (f : D →+* S) (injective : Function.Injective f)
    (I J : Ideal D) (I_nonzero : I ≠ ⊥) (J_nonzero : J ≠ ⊥)
    (a b : D) (a_nonzero : a ≠ 0) (b_nonzero : b ≠ 0)
    (relation : I * Ideal.span {a} = J * Ideal.span {b})
    (m : ℕ) (principal : ((I.map f) ^ m).IsPrincipal) :
    ((J.map f) ^ m).IsPrincipal := by
  have mapped := congrArg (Ideal.map f) relation
  have relation' : I.map f * Ideal.span {f a} = J.map f * Ideal.span {f b} := by
    simpa only [Ideal.map_mul, Ideal.map_span, Set.image_singleton] using mapped
  exact principal_power_of_principal_scaling (I.map f) (J.map f)
    ((Ideal.map_eq_bot_iff_of_injective injective).not.mpr I_nonzero)
    ((Ideal.map_eq_bot_iff_of_injective injective).not.mpr J_nonzero)
    (f a) (f b)
    (fun zero => a_nonzero (injective (by simpa only [map_zero] using zero)))
    (fun zero => b_nonzero (injective (by simpa only [map_zero] using zero)))
    relation' m principal

#print axioms class_eq_of_principal_scaling
#print axioms principal_power_of_principal_scaling
#print axioms mapped_power_of_principal_scaling

end
end BealCM.FiveFibre.GeometricOdd
