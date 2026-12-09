import KummerEisenstein
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

open Polynomial

namespace BealCM

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Transport the integral Eisenstein certificate for the shifted fifth
cyclotomic polynomial across Z → Z₅, then apply Gauss over Q₅. -/
theorem cyclotomic_five_irreducible : Irreducible (cyclotomic 5 ℚ_[5]) := by
  let R := ℤ_[5]
  let j : ℤ →+* R := Int.castRingHom R
  let P : ℤ[X] := (cyclotomic 5 ℤ).comp (X+1)
  let Q := P.map j
  have hm : P.Monic := by
    change ((cyclotomic 5 ℤ).comp (X+1)).leadingCoeff=1
    rw [show (X+1 : ℤ[X]) = X+C 1 by simp,← taylor_apply,leadingCoeff_taylor]
    exact cyclotomic.monic 5 ℤ
  have deg : P.natDegree=4 := by
    change ((cyclotomic 5 ℤ).comp (X+1)).natDegree=4
    rw [show (X+1 : ℤ[X]) = X+C 1 by simp,← taylor_apply,natDegree_taylor,natDegree_cyclotomic]
    decide
  have he := cyclotomic_comp_X_add_one_isEisensteinAt 5
  have hq : Q.IsEisensteinAt (Ideal.span ({5} : Set R)) := by
    apply (hm.map j).isEisensteinAt_of_mem_of_notMem
      (Ideal.isPrime_span_singleton_of_prime (by simpa [R] using (PadicInt.prime_p (p := 5)))).ne_top
    · intro n hn
      change n < (P.map j).natDegree at hn
      rw [hm.natDegree_map] at hn
      have h := Ideal.mem_span_singleton.mp (he.mem hn)
      rw [Ideal.mem_span_singleton]
      change (5:R) ∣ (P.map j).coeff n
      rw [coeff_map]
      have hd := (PadicInt.pow_p_dvd_int_iff (p := 5) 1 (P.coeff n)).mpr (by simpa using h)
      simpa [j] using hd
    · intro h
      apply he.notMem
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h ⊢
      change (5:R)^2 ∣ (P.map j).coeff 0 at h
      rw [coeff_map] at h
      exact (PadicInt.pow_p_dvd_int_iff (p := 5) 2 (P.coeff 0)).mp h
  have hirr : Irreducible Q := hq.irreducible
    (Ideal.isPrime_span_singleton_of_prime (by simpa [R] using (PadicInt.prime_p (p := 5))))
    (hm.map j).isPrimitive (by change 0 < (P.map j).natDegree; rw [hm.natDegree_map,deg]; decide)
  have htr : (taylorEquiv (1:R)) (cyclotomic 5 R)=Q := by
    change (taylor _ _) = _
    simp [taylor_apply,Q,P,j,map_comp,map_cyclotomic]
  have hR : Irreducible (cyclotomic 5 R) := (MulEquiv.irreducible_iff (taylorEquiv (1:R))).mp
    (htr.symm ▸ hirr)
  have hfield := ((cyclotomic.monic 5 R).isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ_[5])).mp hR
  simpa only [map_cyclotomic] using hfield

/-- An element with no fifth root cannot acquire one in a quartic field
extension. The field norm of a putative root would give a fifth root in the base. -/
theorem no_fifth_root_in_quartic {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (h4 : Module.finrank K E=4) (a : K)
    (hno : ∀ x : K, x^5≠a) : ∀ b : E, b^5≠algebraMap K E a := by
  intro b hb
  have ha : a≠0 := by intro h; exact hno 0 (by simp [h])
  have nb : (Algebra.norm K b)^5=a^4 := by
    have h := congrArg (Algebra.norm K) hb
    simpa [Algebra.norm_algebraMap,h4] using h
  have hn : Algebra.norm K b≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at nb
    exact ha (pow_eq_zero nb.symm)
  apply hno (a/Algebra.norm K b)
  rw [div_pow,div_eq_iff (pow_ne_zero 5 hn),nb]
  ring

/-- The true wild quintic layer is cyclic over the quartic fifth cyclotomic field.
This tower has degree 20 over Q₅ and contains every Kummer conjugate. -/
theorem registered_wild_kummer_tower (y : ℤ) (hc : y^4 % 25=11 ∨ y^4 % 25=21) :
    let K := ℚ_[5]
    let T := CyclotomicField 5 K
    let a := -12*(y:K)
    let L := AdjoinRoot ((X:Polynomial T)^5-C (algebraMap K T a))
    Module.finrank K T=4 ∧ Module.finrank T L=5 ∧ Module.finrank K L=20 ∧
      (((X:Polynomial K)^5-C a).map (algebraMap K L)).Splits ∧
      IsCyclic (L ≃ₐ[T] L) ∧ Nat.card (L ≃ₐ[T] L)=5 := by
  classical
  let K := ℚ_[5]
  let T := CyclotomicField 5 K
  let a : K := -12*(y:K)
  let aT := algebraMap K T a
  let P : T[X] := X^5-C aT
  let L := AdjoinRoot P
  haveI : FiniteDimensional K T := IsCyclotomicExtension.finiteDimensional ({5}:Set ℕ) K T
  have h4 : Module.finrank K T=4 := by
    rw [IsCyclotomicExtension.finrank T cyclotomic_five_irreducible]; decide
  have hp : Nat.Prime 5 := by decide
  have hno : ∀ x : K, x^5 ≠ a := (X_pow_sub_C_irreducible_iff_of_prime hp).mp
    (registered_quintic_five_adic y hc)
  have hP : Irreducible P := (X_pow_sub_C_irreducible_iff_of_prime hp).mpr
    (no_fifth_root_in_quartic h4 a hno)
  haveI : Fact (Irreducible P) := ⟨hP⟩
  have hζ : (primitiveRoots 5 T).Nonempty :=
    ⟨_,(mem_primitiveRoots (by decide : 0<5)).mpr (IsCyclotomicExtension.zeta_spec 5 K T)⟩
  haveI : IsSplittingField T L P := isSplittingField_AdjoinRoot_X_pow_sub_C hζ hP
  haveI : IsGalois T L := isGalois_of_isSplittingField_X_pow_sub_C hζ hP L
  haveI : FiniteDimensional T L := IsSplittingField.finiteDimensional L P
  have h5 : Module.finrank T L=5 := finrank_of_isSplittingField_X_pow_sub_C hζ hP L
  have hall : Module.finrank K L=20 := by
    rw [← Module.finrank_mul_finrank K T L,h4,h5]; decide
  have hs := IsSplittingField.splits L P
  have hsK : (((X:K[X])^5-C a).map (algebraMap K L)).Splits := by
    simpa [P,aT,IsScalarTower.algebraMap_apply K T L] using hs
  exact ⟨h4,h5,hall,hsK,isCyclic_of_isSplittingField_X_pow_sub_C hζ hP L,
    (IsGalois.card_aut_eq_finrank T L).trans h5⟩

#print axioms cyclotomic_five_irreducible
#print axioms no_fifth_root_in_quartic
#print axioms registered_wild_kummer_tower
end BealCM
