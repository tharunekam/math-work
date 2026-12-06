import Mathlib

namespace Erdos132.PrimitiveProfile

open Polynomial
open scoped IntermediateField
open Finset

/-- Clear all denominators in an arbitrary finite indexed family. This does not
require the coefficient map to be injective, only nonzero evaluated denominators. -/
theorem common_denominator {R K I : Type*} [CommRing R] [Field K] [Fintype I]
    (e : R →+* K) (x : I → K)
    (hx : ∀ i, ∃ a b : R, e b ≠ 0 ∧ x i = e a / e b) :
    ∃ H : R, ∃ N : I → R, e H ≠ 0 ∧ ∀ i, e (N i) = e H * x i := by
  classical
  choose a b hb h using hx
  let H : R := ∏ i : I, b i
  have hd (i : I) : b i ∣ H := dvd_prod_of_mem b (mem_univ i)
  let c (i : I) : R := (hd i).choose
  have hc (i : I) : H = b i * c i := (hd i).choose_spec
  have hH : e H ≠ 0 := by
    simp only [H, map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)
  refine ⟨H, fun i => a i * c i, hH, ?_⟩
  intro i
  rw [hc i, map_mul, map_mul, h i]
  field_simp [hb i]

/-- The primitive element theorem gives actual rational expressions for every
coordinate simultaneously. The zero-denominator convention in field division
is explicitly eliminated before the common denominator is constructed. -/
theorem primitive_tuple {F E I : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fintype I]
    (x : I → E) :
    ∃ z : E, ∃ H : F[X], ∃ N : I → F[X],
      IntermediateField.adjoin F {z} = ⊤ ∧
      aeval z (minpoly F z) = 0 ∧
      aeval z (derivative (minpoly F z)) ≠ 0 ∧
      aeval z H ≠ 0 ∧ ∀ i, aeval z (N i) = aeval z H * x i := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element F E
  have hfrac (i : I) : ∃ a b : F[X],
      aeval z b ≠ 0 ∧ x i = aeval z a / aeval z b := by
    have hm : x i ∈ IntermediateField.adjoin F {z} := by rw [hz]; trivial
    obtain ⟨a,b,h⟩ := (IntermediateField.mem_adjoin_simple_iff F (x i)).mp hm
    by_cases hb : aeval z b = 0
    · refine ⟨0,1,by simp,?_⟩
      simpa [hb] using h
    · exact ⟨a,b,hb,h⟩
  obtain ⟨H,N,hH,hN⟩ := common_denominator
    (aeval z : F[X] →ₐ[F] E).toRingHom x hfrac
  have hs : (minpoly F z).Separable := Algebra.IsSeparable.isSeparable F z
  exact ⟨z,H,N,hz,minpoly.aeval F z,
    hs.aeval_derivative_ne_zero (minpoly.aeval F z),hH,hN⟩

/-- The squared displacement numerator is homogeneous of degree two in the
common scale. No ordering on the field extension is needed for this step. -/
noncomputable def numSq {F V : Type*} [Field F] (N : V × Fin 2 → F[X]) (i j : V) : F[X] :=
  (N (i,0) - N (j,0))^2 + (N (i,1) - N (j,1))^2

noncomputable def sq {E V : Type*} [Field E] (P : V × Fin 2 → E) (i j : V) : E :=
  (P (i,0) - P (j,0))^2 + (P (i,1) - P (j,1))^2

theorem numerator_scaled {F E V : Type*} [Field F] [Field E] [Algebra F E]
    (P : V × Fin 2 → E) (z : E) (H : F[X]) (N : V × Fin 2 → F[X])
    (hc : ∀ i, aeval z (N i) = aeval z H * P i) (i j : V) :
    aeval z (numSq N i j) = (aeval z H)^2 * sq P i j := by
  simp only [numSq, sq, map_add, map_sub, map_pow, hc]
  ring

/-- A genuine polynomial divisibility witness for every equal squared length,
before specializing the rational-function coefficients. -/
theorem equal_lengths_divisible {F E V : Type*} [Field F] [Field E] [Algebra F E]
    (P : V × Fin 2 → E) (z : E) (H : F[X]) (N : V × Fin 2 → F[X])
    (hc : ∀ i, aeval z (N i) = aeval z H * P i)
    (i j k l : V) (he : sq P i j = sq P k l) :
    minpoly F z ∣ numSq N i j - numSq N k l := by
  apply minpoly.dvd F z
  rw [map_sub, numerator_scaled P z H N hc i j,
    numerator_scaled P z H N hc k l, he, sub_self]

/-- This packages the finite separable field presentation and the exact
equal-distance divisibility constraints in a single endpoint. -/
theorem primitive_distance_profile {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fintype V]
    (P : V × Fin 2 → E) :
    ∃ z : E, ∃ H : F[X], ∃ N : V × Fin 2 → F[X],
      aeval z (minpoly F z) = 0 ∧
      aeval z (derivative (minpoly F z)) ≠ 0 ∧
      aeval z H ≠ 0 ∧
      (∀ i, aeval z (N i) = aeval z H * P i) ∧
      (∀ i j k l, sq P i j = sq P k l →
        minpoly F z ∣ numSq N i j - numSq N k l) := by
  obtain ⟨z,H,N,_,hr,hs,hn,hc⟩ := primitive_tuple (F := F) P
  exact ⟨z,H,N,hr,hs,hn,hc,fun i j k l he =>
    equal_lengths_divisible P z H N hc i j k l he⟩

end Erdos132.PrimitiveProfile

#print axioms Erdos132.PrimitiveProfile.common_denominator
#print axioms Erdos132.PrimitiveProfile.primitive_tuple
#print axioms Erdos132.PrimitiveProfile.numerator_scaled
#print axioms Erdos132.PrimitiveProfile.equal_lengths_divisible
#print axioms Erdos132.PrimitiveProfile.primitive_distance_profile
