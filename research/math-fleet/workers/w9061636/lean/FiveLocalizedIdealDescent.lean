import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Maps

namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- A normalized coefficient-linear projection fixes the original coefficient algebra. -/
theorem linear_retraction_algebraMap
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (projection : B →ₗ[A] A) (one : projection 1 = 1) (a : A) :
    projection (algebraMap A B a) = a := by
  calc
    projection (algebraMap A B a) = projection (a • (1 : B)) := by
      rw [Algebra.smul_def, mul_one]
    _ = a • projection 1 := projection.map_smul a 1
    _ = a := by rw [one]; simp

/-- Coefficient-linear projection sends the extension of an ideal back into that ideal. -/
theorem linear_projection_mem_map
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (projection : B →ₗ[A] A) (I : Ideal A) {b : B}
    (member : b ∈ I.map (algebraMap A B)) : projection b ∈ I := by
  let controlled : Ideal B := {
    carrier := {x | ∀ multiplier : B, projection (multiplier * x) ∈ I}
    zero_mem' := by
      intro multiplier
      simpa only [mul_zero, map_zero] using I.zero_mem
    add_mem' := by
      intro first second first_member second_member multiplier
      rw [mul_add, map_add]
      exact I.add_mem (first_member multiplier) (second_member multiplier)
    smul_mem' := by
      intro coefficient value value_member multiplier
      change projection (multiplier * (coefficient * value)) ∈ I
      rw [← mul_assoc]
      exact value_member (multiplier * coefficient) }
  have included : I.map (algebraMap A B) ≤ controlled := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a in_ideal
    change ∀ multiplier : B, projection (multiplier * algebraMap A B a) ∈ I
    intro multiplier
    rw [mul_comm, ← Algebra.smul_def, projection.map_smul]
    exact I.mul_mem_right (projection multiplier) in_ideal
  simpa only [one_mul] using (included member) 1

/-- Normalization makes coefficient extension reflect membership in every ideal. -/
theorem ideal_mem_of_map_mem
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (projection : B →ₗ[A] A) (one : projection 1 = 1)
    (I : Ideal A) (a : A) (member : algebraMap A B a ∈ I.map (algebraMap A B)) :
    a ∈ I := by
  have projected := linear_projection_mem_map projection I member
  rwa [linear_retraction_algebraMap projection one] at projected

/-- Clearing the same localized denominator preserves reflection of ideal containment. -/
theorem localized_map_le_reflection
    {A B Aopen Bopen : Type*}
    [CommRing A] [CommRing B] [CommRing Aopen] [CommRing Bopen]
    [Algebra A B] [Algebra A Aopen] [Algebra B Bopen]
    (denominator : A)
    [IsLocalization.Away denominator Aopen]
    [IsLocalization.Away (algebraMap A B denominator) Bopen]
    (projection : B →ₗ[A] A) (one : projection 1 = 1)
    (I J : Ideal A)
    (included :
      (I.map (algebraMap A B)).map (algebraMap B Bopen) ≤
        (J.map (algebraMap A B)).map (algebraMap B Bopen)) :
    I.map (algebraMap A Aopen) ≤ J.map (algebraMap A Aopen) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a member
  have in_extension :=
    included (Ideal.mem_map_of_mem (algebraMap B Bopen)
      (Ideal.mem_map_of_mem (algebraMap A B) member))
  obtain ⟨power, in_powers, cleared⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (algebraMap A B denominator)) Bopen
      (J.map (algebraMap A B)) (algebraMap A B a)).mp in_extension
  obtain ⟨exponent, rfl⟩ := in_powers
  have mapped_product :
      algebraMap A B (denominator ^ exponent * a) ∈ J.map (algebraMap A B) := by
    simpa only [map_mul, map_pow] using cleared
  have in_base := ideal_mem_of_map_mem projection one J
    (denominator ^ exponent * a) mapped_product
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers denominator) Aopen J a).mpr
      ⟨denominator ^ exponent, ⟨exponent, rfl⟩, in_base⟩

/-- A generator that descends to the original affine algebra generates the original localized ideal. -/
theorem localized_ideal_equality_of_descended_generator
    {A B Aopen Bopen : Type*}
    [CommRing A] [CommRing B] [CommRing Aopen] [CommRing Bopen]
    [Algebra A B] [Algebra A Aopen] [Algebra B Bopen]
    (denominator : A)
    [IsLocalization.Away denominator Aopen]
    [IsLocalization.Away (algebraMap A B denominator) Bopen]
    (projection : B →ₗ[A] A) (one : projection 1 = 1)
    (I : Ideal A) (generator : A)
    (principal :
      (I.map (algebraMap A B)).map (algebraMap B Bopen) =
        Ideal.span {algebraMap B Bopen (algebraMap A B generator)}) :
    I.map (algebraMap A Aopen) = Ideal.span {algebraMap A Aopen generator} := by
  have mapped_span :
      ((Ideal.span ({generator} : Set A)).map (algebraMap A B)).map
          (algebraMap B Bopen) =
        Ideal.span {algebraMap B Bopen (algebraMap A B generator)} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  have same :
      (I.map (algebraMap A B)).map (algebraMap B Bopen) =
        ((Ideal.span ({generator} : Set A)).map (algebraMap A B)).map
          (algebraMap B Bopen) := principal.trans mapped_span.symm
  have descended :
      I.map (algebraMap A Aopen) =
        (Ideal.span ({generator} : Set A)).map (algebraMap A Aopen) :=
    le_antisymm
      (localized_map_le_reflection denominator projection one I _ same.le)
      (localized_map_le_reflection denominator projection one _ I same.ge)
  rw [descended, Ideal.map_span, Set.image_singleton]

#print axioms linear_retraction_algebraMap
#print axioms linear_projection_mem_map
#print axioms ideal_mem_of_map_mem
#print axioms localized_map_le_reflection
#print axioms localized_ideal_equality_of_descended_generator

end
end BealCM.FiveFibre.Normalization
