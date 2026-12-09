import FiveIntegralBaseChange
import WildKummerTower
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Φ₅(1+X²), the polynomial of a square root of ζ−1. -/
def binaryOctic (R : Type*) [CommRing R] : R[X] :=
  X^8+C 5*X^6+C 10*X^4+C 10*X^2+C 5

theorem octic_monic {R : Type*} [CommRing R] : (binaryOctic R).Monic := by
  unfold binaryOctic; monicity!
theorem octic_degree {R : Type*} [CommRing R] [Nontrivial R] : (binaryOctic R).natDegree=8 := by
  unfold binaryOctic; compute_degree!

theorem octic_irreducible : Irreducible (binaryOctic ℚ_[5]) := by
  let R := ℤ_[5]
  have hp : Prime (5:R) := PadicInt.prime_p
  have hnot : ¬(5:R)^2∣5 := by
    intro h
    have he := (PadicInt.pow_p_dvd_int_iff (p:=5) 2 (5:ℤ)).mp (by simpa using h)
    norm_num at he
  have eisen : (binaryOctic R).IsEisensteinAt (Ideal.span ({5}:Set R)) := by
    apply octic_monic.isEisensteinAt_of_mem_of_notMem (Ideal.isPrime_span_singleton_of_prime hp).ne_top
    · intro n hn
      rw [octic_degree] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> norm_num [binaryOctic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      simpa [binaryOctic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] using hnot
  have hr := eisen.irreducible (Ideal.isPrime_span_singleton_of_prime hp) octic_monic.isPrimitive
    (by rw [octic_degree]; decide)
  have hk := (octic_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map
    (f:=binaryOctic R) (K:=ℚ_[5])).mp hr
  simpa [binaryOctic] using hk

/-- A root of the canonical octic cannot lie in a degree-twenty extension.
In particular ζ−1 stays nonsquare even over the wild Kummer field. -/
theorem no_square_cyclotomic_uniformizer {E : Type*} [Field E] [Algebra ℚ_[5] E]
    [FiniteDimensional ℚ_[5] E] (h20 : Module.finrank ℚ_[5] E=20)
    (z : E) (hz : z^4+z^3+z^2+z+1=0) : ∀v:E, v^2≠z-1 := by
  intro v hv
  have zform : z=1+v^2 := by linear_combination -hv
  rw [zform] at hz
  have hroot : aeval v (binaryOctic ℚ_[5])=0 := by
    simp [binaryOctic]
    <;> linear_combination hz
  have hm := minpoly.eq_of_irreducible_of_monic octic_irreducible hroot octic_monic
  have hd := minpoly.degree_dvd (show IsIntegral ℚ_[5] v from ⟨binaryOctic _,octic_monic,hroot⟩)
  rw [←hm,octic_degree,h20] at hd
  norm_num at hd

theorem registered_cyclo_irreducible : Irreducible (fifthCycloPoly ℚ_[5]) := by
  have h := BealCM.cyclotomic_five_irreducible
  rw [cyclotomic_prime] at h
  convert h using 1
  simp [fifthCycloPoly,Finset.sum_range_succ]
  <;> ring

/-- The generic fibre of the integral three-step ring is a field of degree
forty over Q₅, in the exact residue classes from the registered problem. -/
theorem registered_generic_fibre (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let K := ℚ_[5]
    let a := -12*(y:K)
    IsDomain (BinaryRing a) ∧ Module.finrank K (BinaryRing a)=40 := by
  let K := ℚ_[5]
  let a := -12*(y:K)
  let T := Cyclo K
  let E := KummerRing a
  let L := BinaryRing a
  haveI : Fact (Irreducible (fifthCycloPoly K)) := ⟨registered_cyclo_irreducible⟩
  haveI : FiniteDimensional K T := cyclo_monic.finite_adjoinRoot
  have h4 : Module.finrank K T=4 := by
    change Module.finrank K (K[X] ⧸ Ideal.span {fifthCycloPoly K})=4
    rw [finrank_quotient_span_eq_natDegree]
    unfold fifthCycloPoly; compute_degree!
  have no5 := (X_pow_sub_C_irreducible_iff_of_prime (by decide : Nat.Prime 5)).mp
    (BealCM.registered_quintic_five_adic y hc)
  have hP : Irreducible (radicalPoly 5 (baseMap K a)) :=
    (X_pow_sub_C_irreducible_iff_of_prime (by decide : Nat.Prime 5)).mpr
      (BealCM.no_fifth_root_in_quartic h4 a no5)
  haveI : Fact (Irreducible (radicalPoly 5 (baseMap K a))) := ⟨hP⟩
  haveI : FiniteDimensional T E := (monic_X_pow_sub_C _ (by decide : 5≠0)).finite_adjoinRoot
  haveI : FiniteDimensional K E := Module.Finite.trans T E
  have h5 : Module.finrank T E=5 := by
    change Module.finrank T (T[X] ⧸ Ideal.span {radicalPoly 5 (baseMap K a)})=5
    rw [finrank_quotient_span_eq_natDegree,natDegree_X_pow_sub_C]
  have h20 : Module.finrank K E=20 := by rw [←Module.finrank_mul_finrank K T E,h4,h5]; decide
  have hζ := congrArg (cycloMap a) (zeta_sum K)
  simp only [map_add,map_pow,map_one,map_zero] at hζ
  have hQ : Irreducible (radicalPoly 2 (zetaK a-1)) :=
    (X_pow_sub_C_irreducible_iff_of_prime (by decide : Nat.Prime 2)).mpr
      (no_square_cyclotomic_uniformizer h20 (zetaK a) hζ)
  haveI : Fact (Irreducible (radicalPoly 2 (zetaK a-1))) := ⟨hQ⟩
  haveI : FiniteDimensional E L := (monic_X_pow_sub_C _ (by decide : 2≠0)).finite_adjoinRoot
  have h2 : Module.finrank E L=2 := by
    change Module.finrank E (E[X] ⧸ Ideal.span {radicalPoly 2 (zetaK a-1)})=2
    rw [finrank_quotient_span_eq_natDegree,natDegree_X_pow_sub_C]
  exact ⟨inferInstance,by rw [←Module.finrank_mul_finrank K E L,h20,h2]; decide⟩

theorem registered_integral_domain (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    IsDomain (BinaryRing (-12*(y:ℤ_[5]))) := by
  let a := -12*(y:ℤ_[5])
  let f := algebraMap ℤ_[5] ℚ_[5]
  let F := mapBinary f a
  haveI : IsDomain (BinaryRing (f a)) := by
    simpa [f,a] using (registered_generic_fibre y hc).1
  have inj : Function.Injective F := mapBinary_injective _ _ (IsFractionRing.injective _ _)
  haveI : Nontrivial (BinaryRing a) :=
    ⟨⟨0,1,fun h => zero_ne_one (by simpa only [map_zero,map_one] using congrArg F h)⟩⟩
  haveI : NoZeroDivisors (BinaryRing a) := {
    eq_zero_or_eq_zero_of_mul_eq_zero := by
      intro x v H
      have eq := congrArg F H
      rw [map_mul,map_zero] at eq
      exact (mul_eq_zero.mp eq).imp (fun h=>inj (h.trans (map_zero F).symm))
        (fun h=>inj (h.trans (map_zero F).symm)) }
  infer_instance

#print axioms octic_irreducible
#print axioms registered_generic_fibre
#print axioms registered_integral_domain
end
end BealCM.FiveFibre.IntegralTower
