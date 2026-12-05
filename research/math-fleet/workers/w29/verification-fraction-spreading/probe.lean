import OMAStatements.S_mo_361229
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

namespace ProfiniteDomain.GenericLine
open Polynomial
noncomputable def genericLinePolynomialCoordinates {E : Type*} [Field E] {n : ℕ} (p : Fin n → Fin 3 → E) : Fin (n + 1) → E[X] := Fin.cons X fun i => C (p i 2 / p i 0) + C (p i 1 / p i 0) * X
end ProfiniteDomain.GenericLine

namespace ProfiniteDomain.Decomposition
abbrev Stalk {R : Type} [CommRing R] (m : MaximalSpectrum R) := Localization.AtPrime m.1
end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.PointBounds

open scoped nonZeroDivisors

/-- A finite-type subalgebra of the fraction field of R agrees with R on a
nonempty principal open. The field embedding is part of the actual algebra tower. -/
theorem exists_away_isLocalization_of_fraction_embedding
    (R T K : Type*) [CommRing R] [IsDomain R] [CommRing T] [Field K]
    [Algebra R T] [Algebra R K] [Algebra T K] [IsScalarTower R T K]
    [IsFractionRing R K] [Algebra.FiniteType R T]
    (hTK : Function.Injective (algebraMap T K)) :
    ∃ f : R, f ≠ 0 ∧
      IsLocalization.Away f (Localization.Away (algebraMap R T f)) := by
  classical
  have hRT : Function.Injective (algebraMap R T) := by
    intro a b hab
    apply IsFractionRing.injective R K
    simpa only [IsScalarTower.algebraMap_apply R T K] using
      congrArg (algebraMap T K) hab
  have : IsDomain T := hTK.isDomain (algebraMap T K)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := T)
  obtain ⟨f, hf⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors R) s (algebraMap T K)
  have hf0 : (f : R) ≠ 0 := nonZeroDivisors.ne_zero f.property
  have hfT : algebraMap R T (f : R) ≠ 0 := by
    intro h
    exact hf0 (hRT (h.trans (map_zero _).symm))
  have hden : ∀ x ∈ Algebra.adjoin R (s : Set T),
      ∃ (m : ℕ) (a : R), algebraMap R T (f : R) ^ m * x = algebraMap R T a := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha⟩ := hf x hx
      refine ⟨1, a, ?_⟩
      apply hTK
      simpa only [pow_one, map_mul, ← IsScalarTower.algebraMap_apply R T K,
        Algebra.smul_def] using ha.symm
    | algebraMap a =>
      exact ⟨0, a, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, a, ha⟩ := hx
      obtain ⟨n, b, hb⟩ := hy
      refine ⟨m + n, a * (f : R) ^ n + b * (f : R) ^ m, ?_⟩
      simp only [map_add, map_mul, map_pow, ← ha, ← hb]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨m, a, ha⟩ := hx
      obtain ⟨n, b, hb⟩ := hy
      refine ⟨m + n, a * b, ?_⟩
      rw [map_mul, ← ha, ← hb]
      ring
  have hall : ∀ x : T,
      ∃ (m : ℕ) (a : R), algebraMap R T (f : R) ^ m * x = algebraMap R T a :=
    fun x => hden x (by rw [hs]; trivial)
  let U := Localization.Away (algebraMap R T (f : R))
  have hTU : Function.Injective (algebraMap T U) :=
    IsLocalization.injective U (powers_le_nonZeroDivisors_of_noZeroDivisors hfT)
  have hRU : Function.Injective (algebraMap R U) := by
    intro a b hab
    apply hRT
    apply hTU
    simpa only [← IsScalarTower.algebraMap_apply R T U] using hab
  refine ⟨f, hf0, ?_⟩
  apply IsLocalization.Away.mk
  · rw [IsScalarTower.algebraMap_apply R T U]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap R T (f : R))
  · intro z
    let x := (IsLocalization.Away.sec (algebraMap R T (f : R)) z).1
    let n := (IsLocalization.Away.sec (algebraMap R T (f : R)) z).2
    have hx : z * algebraMap T U (algebraMap R T (f : R)) ^ n = algebraMap T U x := by
      simpa only [map_pow] using
        IsLocalization.Away.sec_spec (S := U) (algebraMap R T (f : R)) z
    obtain ⟨m, a, ha⟩ := hall x
    refine ⟨n + m, a, ?_⟩
    rw [IsScalarTower.algebraMap_apply R T U, pow_add, ← mul_assoc, hx]
    calc
      _ = algebraMap T U (algebraMap R T (f : R) ^ m * x) := by
        simp only [map_mul, map_pow, mul_comm]
      _ = algebraMap T U (algebraMap R T a) := congrArg (algebraMap T U) ha
      _ = algebraMap R U a := (IsScalarTower.algebraMap_apply R T U a).symm
  · intro a b hab
    exact ⟨0, by simpa using hRU hab⟩

theorem exists_away_equiv_of_fraction_embedding
    (R T K : Type*) [CommRing R] [IsDomain R] [CommRing T] [Field K]
    [Algebra R T] [Algebra R K] [Algebra T K] [IsScalarTower R T K]
    [IsFractionRing R K] [Algebra.FiniteType R T]
    (hTK : Function.Injective (algebraMap T K)) :
    ∃ f : R, f ≠ 0 ∧
      Nonempty (Localization.Away f ≃ₐ[R] Localization.Away (algebraMap R T f)) := by
  obtain ⟨f, hf, hloc⟩ := exists_away_isLocalization_of_fraction_embedding R T K hTK
  letI := hloc
  exact ⟨f, hf, ⟨IsLocalization.algEquiv (Submonoid.powers f) _ _⟩⟩

end ProfiniteDomain.PointBounds





namespace ProfiniteDomain.Spreading

open scoped nonZeroDivisors

section CanonicalMap

variable (A K : Type*) [CommRing A] [IsDomain A] [Field K]
variable [Algebra A K] [IsFractionRing A K]

/-- The canonical embedding of a nonempty principal open into the fraction field. -/
noncomputable def awayToFraction (f : A) (hf : f ≠ 0) :
    Localization.Away f →ₐ[A] K :=
  Localization.mapToFractionRing K (Submonoid.powers f) (Localization.Away f)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

@[simp]
theorem awayToFraction_algebraMap (f : A) (hf : f ≠ 0) (a : A) :
    awayToFraction A K f hf (algebraMap A (Localization.Away f) a) =
      algebraMap A K a :=
  (awayToFraction A K f hf).commutes a

theorem awayToFraction_injective (f : A) (hf : f ≠ 0) :
    Function.Injective (awayToFraction A K f hf) := by
  let L := Localization.Away f
  have hL : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers f) (awayToFraction A K f hf).toRingHom).mpr
  intro x y
  change algebraMap A L x = algebraMap A L y ↔
    awayToFraction A K f hf (algebraMap A L x) =
      awayToFraction A K f hf (algebraMap A L y)
  rw [awayToFraction_algebraMap, awayToFraction_algebraMap]
  exact hL.eq_iff.trans (IsFractionRing.injective A K).eq_iff.symm

end CanonicalMap

section FiniteTypeLift

variable (k A C K : Type*) [CommRing k] [CommRing A] [IsDomain A]
variable [CommRing C] [Field K] [Algebra k A] [Algebra k C] [Algebra k K]
variable [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
variable [Algebra.FiniteType k C]

/-- Any finite-type algebra mapped to the fraction field descends into one nonempty
principal open of the original domain. The map commutes with the actual ambient embedding. -/
theorem exists_away_lift_of_finiteType (φ : C →ₐ[k] K) :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : C →ₐ[k] Localization.Away f,
      ((awayToFraction A K f hf).restrictScalars k).comp g = φ := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := C)
  let T : Subalgebra A K := Algebra.adjoin A (φ '' (s : Set C))
  let : Algebra.FiniteType A T :=
    Algebra.FiniteType.adjoin_of_finite (s.finite_toSet.image φ)
  have htop : (⊤ : Subalgebra k C) ≤ (T.restrictScalars k).comap φ := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro c hc
    change φ c ∈ T
    exact Algebra.subset_adjoin ⟨c, hc, rfl⟩
  let i : C →ₐ[k] T := φ.codRestrict (T.restrictScalars k)
    (fun c => htop (show c ∈ (⊤ : Subalgebra k C) from trivial))
  have hTK : Function.Injective (algebraMap T K) := Subtype.val_injective
  obtain ⟨f, hf, ⟨e⟩⟩ :=
    PointBounds.exists_away_equiv_of_fraction_embedding A T K hTK
  let U := Localization.Away (algebraMap A T f)
  have hu : IsUnit (T.val (algebraMap A T f)) := by
    change IsUnit (algebraMap A K f)
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hf
    apply IsFractionRing.injective A K
    simpa only [map_zero] using h
  let uK : U →ₐ[A] K :=
    IsLocalization.Away.liftAlgHom (A := A) (R := T) (S := U) (P := K)
      (f := T.val) (algebraMap A T f) hu
  have huK (t : T) : uK (algebraMap T U t) = (t : K) :=
    IsLocalization.Away.lift_eq (S := U) (g := T.val.toRingHom)
      (algebraMap A T f) hu t
  have he : uK.comp e.toAlgHom = awayToFraction A K f hf :=
    (IsLocalization.algHom_subsingleton (Submonoid.powers f)).elim _ _
  let g : C →ₐ[k] Localization.Away f :=
    (e.symm.toAlgHom.restrictScalars k).comp ((IsScalarTower.toAlgHom k T U).comp i)
  refine ⟨f, hf, g, ?_⟩
  apply AlgHom.ext
  intro c
  change awayToFraction A K f hf (e.symm (algebraMap T U (i c))) = φ c
  rw [← he]
  change uK (e (e.symm (algebraMap T U (i c)))) = φ c
  rw [e.apply_symm_apply]
  exact huK (i c)

/-- An injective ambient map gives an injective map into the same principal open. -/
theorem exists_away_lift_of_finiteType_injective (φ : C →ₐ[k] K)
    (hφ : Function.Injective φ) :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : C →ₐ[k] Localization.Away f,
      Function.Injective g ∧ ((awayToFraction A K f hf).restrictScalars k).comp g = φ := by
  obtain ⟨f, hf, g, hg⟩ := exists_away_lift_of_finiteType k A C K φ
  refine ⟨f, hf, g, ?_, hg⟩
  intro c d h
  apply hφ
  rw [← DFunLike.congr_fun hg c, ← DFunLike.congr_fun hg d]
  exact congrArg (awayToFraction A K f hf) h

end FiniteTypeLift

end ProfiniteDomain.Spreading




universe v

namespace ProfiniteDomain.ArithmeticSpecialization

open NumberField

/-- The norm of the principal ideal gives a nonzero rational integer divisible by x. -/
theorem exists_nonzero_integer_multiple (K : Type*) [Field K] [NumberField K]
    (x : RingOfIntegers K) (hx : x ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧ x ∣ (z : RingOfIntegers K) := by
  let I : Ideal (RingOfIntegers K) := Ideal.span {x}
  have hI : I ≠ ⊥ := by
    intro hzero
    have hxI : x ∈ I := Ideal.subset_span (by simp)
    rw [hzero] at hxI
    exact hx ((Ideal.mem_bot).mp hxI)
  have hn : Ideal.absNorm I ≠ 0 := by
    intro hzero
    exact hI (Ideal.absNorm_eq_zero_iff.mp hzero)
  refine ⟨(Ideal.absNorm I : ℤ), by exact_mod_cast hn, ?_⟩
  have hz := Ideal.absNorm_mem I
  change (Ideal.absNorm I : RingOfIntegers K) ∈ Ideal.span {x} at hz
  simpa only [Int.cast_natCast] using Ideal.mem_span_singleton.mp hz

theorem map_ne_zero_of_dvd_integer (K : Type*) [Field K] [NumberField K]
    (x : RingOfIntegers K) (z : ℤ) (hdiv : x ∣ (z : RingOfIntegers K))
    (F : Type*) [Field F] (φ : RingOfIntegers K →+* F) (hz : (z : F) ≠ 0) :
    φ x ≠ 0 := by
  obtain ⟨y, hy⟩ := hdiv
  intro hzero
  have h := congrArg φ hy
  rw [map_intCast, map_mul, hzero, zero_mul] at h
  exact hz h

/-- Finitely many nonzero coefficients or denominators survive every field map
whose characteristic avoids one fixed nonzero integer. -/
theorem exists_integer_preserving_finite_nonzero (K : Type*) [Field K] [NumberField K]
    (s : Finset (RingOfIntegers K)) (hs : ∀ x ∈ s, x ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧
      ∀ (F : Type*) [Field F] (φ : RingOfIntegers K →+* F),
        (z : F) ≠ 0 → ∀ x ∈ s, φ x ≠ 0 := by
  classical
  have hp : (∏ x ∈ s, x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
  obtain ⟨z, hz, hdiv⟩ := exists_nonzero_integer_multiple K (∏ x ∈ s, x) hp
  refine ⟨z, hz, fun F _ φ hzF x hx => ?_⟩
  exact map_ne_zero_of_dvd_integer K x z
    ((Finset.dvd_prod_of_mem (fun y => y) hx).trans hdiv) F φ hzF

theorem exists_integer_preserving_polynomial_nonzero (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (P : MvPolynomial ι (RingOfIntegers K)) (hP : P ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧
      ∀ (F : Type*) [Field F] (φ : RingOfIntegers K →+* F),
        (z : F) ≠ 0 → P.map φ ≠ 0 := by
  classical
  have hex : ∃ d, P.coeff d ≠ 0 := by
    by_contra h
    push_neg at h
    exact hP (MvPolynomial.ext P 0 (fun d => by simpa only [MvPolynomial.coeff_zero] using h d))
  obtain ⟨d, hd⟩ := hex
  obtain ⟨z, hz, hdiv⟩ := exists_nonzero_integer_multiple K (P.coeff d) hd
  refine ⟨z, hz, fun F _ φ hzF hzero => ?_⟩
  apply map_ne_zero_of_dvd_integer K (P.coeff d) z hdiv F φ hzF
  have h := congrArg (MvPolynomial.coeff d) hzero
  simpa only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] using h

/-- An irreducibility certificate on one algebraic-integer open also holds away
from one rational integer, with the identical specialized polynomial. -/
theorem exists_integer_irreducible_specializations_of_away
    (K : Type*) [Field K] [NumberField K] {ι : Type*}
    (P : MvPolynomial ι (RingOfIntegers K))
    (f : RingOfIntegers K) (hf : f ≠ 0)
    (hP : ∀ (F : Type v) [Field F] (ψ : Localization.Away f →+* F),
      Irreducible (P.map (ψ.comp (algebraMap (RingOfIntegers K) (Localization.Away f))))) :
    ∃ z : ℤ, z ≠ 0 ∧
      ∀ (F : Type v) [Field F] (φ : RingOfIntegers K →+* F),
        (z : F) ≠ 0 → Irreducible (P.map φ) := by
  obtain ⟨z, hz, hdiv⟩ := exists_nonzero_integer_multiple K f hf
  refine ⟨z, hz, fun F _ φ hzF => ?_⟩
  have hu : IsUnit (φ f) :=
    isUnit_iff_ne_zero.mpr (map_ne_zero_of_dvd_integer K f z hdiv F φ hzF)
  let ψ : Localization.Away f →+* F := IsLocalization.Away.lift f hu
  have h := hP F ψ
  simpa only [ψ, IsLocalization.Away.lift_comp] using h

end ProfiniteDomain.ArithmeticSpecialization

namespace ProfiniteDomain.ArithmeticSpecialization

open NumberField Polynomial

/-- A single rational integer clears the denominators of every member of a finite
subset of a number field, with the actual map from the localized number ring. -/
theorem exists_integer_open_containing_coefficients (K : Type*) [Field K] [NumberField K]
    (s : Finset K) :
    ∃ (z : ℤ) (hz : (z : RingOfIntegers K) ≠ 0), ∀ x ∈ s,
      x ∈ Set.range (Spreading.awayToFraction (RingOfIntegers K) K (z : RingOfIntegers K) hz) := by
  classical
  let O := RingOfIntegers K
  let A := Algebra.adjoin ℤ (s : Set K)
  letI : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  obtain ⟨f, hf, g, hg⟩ := Spreading.exists_away_lift_of_finiteType ℤ O A K A.val
  obtain ⟨z, hz, hd⟩ := exists_nonzero_integer_multiple K f hf
  have hzO : (z : O) ≠ 0 := Int.cast_ne_zero.mpr hz
  let Z := Localization.Away (z : O)
  let hZ := Spreading.awayToFraction O K (z : O) hzO
  have hu : IsUnit (algebraMap O Z f) := isUnit_of_dvd_unit ((algebraMap O Z).map_dvd hd)
    (IsLocalization.Away.algebraMap_isUnit (S := Z) (z : O))
  let j : Localization.Away f →ₐ[O] Z :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId O Z) f hu
  have diag : hZ.comp j = Spreading.awayToFraction O K f hf :=
    (IsLocalization.algHom_subsingleton (Submonoid.powers f)).elim _ _
  refine ⟨z, hzO, fun x hx => ?_⟩
  let a : A := ⟨x, Algebra.subset_adjoin hx⟩
  exact ⟨j (g a), (DFunLike.congr_fun diag (g a)).trans (DFunLike.congr_fun hg a)⟩

/-- A monic primitive hypersurface equation over a number field is defined,
still monic, over one rational-integer localization of its number ring. -/
theorem exists_monic_model_over_integer_open (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (P : Polynomial (MvPolynomial ι K)) (hP : P.Monic) :
    ∃ (z : ℤ) (hz : (z : RingOfIntegers K) ≠ 0)
      (Q : Polynomial (MvPolynomial ι (Localization.Away (z : RingOfIntegers K)))),
      Q.Monic ∧ Q.map (MvPolynomial.map (Spreading.awayToFraction (RingOfIntegers K) K
        (z : RingOfIntegers K) hz).toRingHom) = P := by
  classical
  let S := P.coeffs.biUnion fun q => q.coeffs
  obtain ⟨z,hz,hS⟩ := exists_integer_open_containing_coefficients K S
  let ρ := Spreading.awayToFraction (RingOfIntegers K) K (z : RingOfIntegers K) hz
  have hc (q : MvPolynomial ι K) (hq : q ∈ P.coeffs) :
      q ∈ Set.range (MvPolynomial.map ρ.toRingHom) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun c hc => hS c (Finset.mem_biUnion.mpr ⟨q,hq,hc⟩)
  let f : MvPolynomial ι (Localization.Away (z : RingOfIntegers K)) →+* MvPolynomial ι K := MvPolynomial.map ρ.toRingHom
  have hcoeff (n : ℕ) : P.coeff n ∈ Set.range f := by
    by_cases hn : P.coeff n = 0
    · exact ⟨0, (map_zero f).trans hn.symm⟩
    · exact hc _ (Polynomial.coeff_mem_coeffs hn)
  have hp : P ∈ Polynomial.lifts f := (Polynomial.lifts_iff_coeff_lifts P).mpr hcoeff
  obtain ⟨Q,hQ⟩ := (Polynomial.mem_lifts P).mp hp
  refine ⟨z,hz,Q,?_,hQ⟩
  apply Polynomial.monic_of_injective (MvPolynomial.map_injective _
    (Spreading.awayToFraction_injective (RingOfIntegers K) K (z : RingOfIntegers K) hz))
  change (Q.map f).Monic
  rw [hQ]
  exact hP

end ProfiniteDomain.ArithmeticSpecialization
namespace ProfiniteDomain.Spreading

/-- Two finitely generated integral models of the same function field have
isomorphic nonempty principal opens over their original base ring. The base is
allowed to be the integers even when the relative transcendence degree is positive. -/
theorem common_principal_open_of_same_fraction_field
    (k A B K : Type*) [CommRing k] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field K] [Algebra k A] [Algebra k B] [Algebra k K]
    [Algebra A K] [Algebra B K] [IsScalarTower k A K] [IsScalarTower k B K]
    [IsFractionRing A K] [IsFractionRing B K] [Algebra.FiniteType k A] [Algebra.FiniteType k B] :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧
      Nonempty (Localization.Away a ≃ₐ[k] Localization.Away b) := by
  obtain ⟨f, hf, j, _, hj⟩ := exists_away_lift_of_finiteType_injective k A B K
    (IsScalarTower.toAlgHom k B K) (IsFractionRing.injective B K)
  let T := Localization.Away f
  let ι := awayToFraction A K f hf
  letI : Algebra B T := j.toRingHom.toAlgebra
  letI : Algebra T K := ι.toRingHom.toAlgebra
  letI : IsScalarTower k B T := IsScalarTower.of_algHom j
  letI : IsScalarTower B T K := IsScalarTower.of_algebraMap_eq fun x =>
    (DFunLike.congr_fun hj x).symm
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans
    (R := k) (S := A) (A := T) inferInstance inferInstance
  letI : Algebra.FiniteType B T := Algebra.FiniteType.of_restrictScalars_finiteType k B T
  obtain ⟨b, hb, hU⟩ := PointBounds.exists_away_isLocalization_of_fraction_embedding B T K
    (awayToFraction_injective A K f hf)
  let U := Localization.Away (algebraMap B T b)
  letI : IsLocalization.Away b U := hU
  letI : IsDomain U := IsLocalization.Away.isDomain U hb
  letI : Algebra.IsStandardOpenImmersion A T := ⟨f, inferInstance⟩
  letI : Algebra.IsStandardOpenImmersion T U := inferInstance
  letI : Algebra.IsStandardOpenImmersion A U := Algebra.IsStandardOpenImmersion.trans A T U
  obtain ⟨a, ha⟩ := @Algebra.IsStandardOpenImmersion.exists_away A U _ _ _ inferInstance
  letI : IsLocalization.Away a U := ha
  have ha0 : a ≠ 0 := fun h => (IsLocalization.Away.algebraMap_isUnit (S := U) a).ne_zero (by simp [h])
  let ea : Localization.Away a ≃ₐ[A] U := IsLocalization.algEquiv (Submonoid.powers a) _ _
  let eb : Localization.Away b ≃ₐ[B] U := IsLocalization.algEquiv (Submonoid.powers b) _ _
  exact ⟨a,b,ha0,hb,⟨(ea.restrictScalars k).trans (eb.restrictScalars k).symm⟩⟩

end ProfiniteDomain.Spreading
namespace ProfiniteDomain.Spreading

/-- Integral models of a common fraction field have isomorphic principal opens. -/
theorem common_integer_principal_open_of_same_fraction_field
    (A B K : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field K]
    [Algebra A K] [Algebra B K] [IsFractionRing A K] [IsFractionRing B K]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (Localization.Away a ≃+* Localization.Away b) := by
  obtain ⟨a,b,ha,hb,⟨e⟩⟩ := common_principal_open_of_same_fraction_field ℤ A B K
  exact ⟨a,b,ha,hb,⟨e.toRingEquiv⟩⟩

end ProfiniteDomain.Spreading
namespace ProfiniteDomain.Spreading

open Polynomial

/-- If the image of an affine model contains the integral constants and field
generators, it has the specified fraction field. -/
theorem fraction_ring_of_generators_in_range
    (O k A K : Type*) [CommRing O] [Field k] [CommRing A] [IsDomain A] [Field K]
    [Algebra O k] [IsFractionRing O k] [Algebra k K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K))
    (hc : ∀ a : O, algebraMap k K (algebraMap O k a) ∈ Set.range (algebraMap A K))
    (s : Set K) (hs : s ⊆ Set.range (algebraMap A K)) (hgen : IntermediateField.adjoin k s = ⊤) :
    IsFractionRing A K := by
  let f : FractionRing A →+* K := IsFractionRing.lift hinj
  have hmem {x : K} (hx : x ∈ Set.range (algebraMap A K)) : x ∈ f.fieldRange := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨algebraMap A (FractionRing A) a, IsFractionRing.lift_algebraMap hinj a⟩
  have hbase (c : k) : algebraMap k K c ∈ f.fieldRange := by
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective O c
    rw [map_div₀]
    exact f.fieldRange.div_mem (hmem (hc a)) (hmem (hc b))
  let L : IntermediateField k K := f.fieldRange.toIntermediateField hbase
  have hle : IntermediateField.adjoin k s ≤ L := IntermediateField.adjoin_le_iff.mpr fun _ hx => hmem (hs hx)
  have hsurj (x : K) : ∃ w, f w = x := hle (hgen ▸ IntermediateField.mem_top)
  letI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr hinj
  apply IsFractionRing.of_field A K
  intro x
  obtain ⟨w,rfl⟩ := hsurj x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A w
  refine ⟨a,b,?_⟩
  simp [f]

/-- A monic integral lift of a primitive equation defines an affine domain
whose fraction field is the original function field. -/
theorem fraction_field_of_primitive_monic_lift
    (O k K : Type*) [CommRing O] [IsDomain O] [Field k] [Field K]
    [Algebra O k] [IsFractionRing O k] [Algebra k K] {ι : Type*}
    (t : ι → K) (y : K) (Q : Polynomial (MvPolynomial ι O)) (hQ : Q.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t : MvPolynomial ι k →ₐ[k] K).toRingHom y f = 0 ↔
      Q.map (MvPolynomial.map (algebraMap O k)) ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤) :
    let A := Polynomial (MvPolynomial ι O) ⧸ Ideal.span {Q}
    IsDomain A ∧ ∃ α : Algebra A K, @IsFractionRing A _ K _ α := by
  classical
  let φ := MvPolynomial.map (σ := ι) (algebraMap O k)
  let g := (Polynomial.eval₂RingHom (MvPolynomial.aeval t : MvPolynomial ι k →ₐ[k] K).toRingHom y).comp
    (Polynomial.mapRingHom φ)
  let I := Ideal.span {Q}
  let A := Polynomial (MvPolynomial ι O) ⧸ I
  have hg (f : Polynomial (MvPolynomial ι O)) : g f = 0 ↔ f ∈ I := by
    change eval₂ _ y (f.map φ) = 0 ↔ f ∈ Ideal.span {Q}
    rw [hker, Ideal.mem_span_singleton]
    exact Polynomial.map_dvd_map φ (MvPolynomial.map_injective _ (IsFractionRing.injective O k)) hQ
  let j : A →+* K := Ideal.Quotient.lift I g fun f hf => (hg f).mpr hf
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hg f).mp ha)
  letI : IsDomain A := Function.Injective.isDomain j hj
  letI : Algebra A K := j.toAlgebra
  refine ⟨inferInstance, j.toAlgebra, fraction_ring_of_generators_in_range O k A K hj ?_
    (Set.range t ∪ {y}) ?_ hgen⟩
  · intro a
    refine ⟨Ideal.Quotient.mk I (C (MvPolynomial.C a)), ?_⟩
    change g (C (MvPolynomial.C a)) = _
    simp [g, φ]
  · rintro x (⟨i,rfl⟩ | hw)
    · refine ⟨Ideal.Quotient.mk I (C (MvPolynomial.X i)), ?_⟩
      change g (C (MvPolynomial.X i)) = _
      simp [g, φ]
    · obtain rfl : x = y := hw
      refine ⟨Ideal.Quotient.mk I X, ?_⟩
      change g X = _
      simp [g, φ]

end ProfiniteDomain.Spreading
namespace ProfiniteDomain.PointBounds


/-- A monic model over the integer localization of a number ring is of finite
type over the canonical integer algebra, including when presented by AdjoinRoot. -/
theorem number_ring_monic_adjoinRoot_int_finiteType (K : Type) [Field K] [NumberField K]
    (s : ℤ) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : NumberField.RingOfIntegers K))))
    (hQ : Q.Monic) :
    @Algebra.FiniteType ℤ (AdjoinRoot Q) _ _ (Ring.toIntAlgebra _) := by
  let O := NumberField.RingOfIntegers K
  let L := Localization.Away (s : O)
  let V := MvPolynomial (Fin d) L
  let A := AdjoinRoot Q
  have hL : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (S := O) inferInstance inferInstance
  have hV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (S := L) hL inferInstance
  letI : Module.Finite V A := hQ.finite_adjoinRoot
  have hA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := V) hV inferInstance
  have transfer {β γ : Algebra ℤ A} (h : @Algebra.FiniteType ℤ A _ _ β) :
      @Algebra.FiniteType ℤ A _ _ γ := (Subsingleton.elim β γ) ▸ h
  exact transfer hA
end ProfiniteDomain.PointBounds

namespace OMA.R_mo_361229_R1_H3_R1_H1_R1_H1_R1

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A common arithmetic chart with an absolutely irreducible generic plane section. -/
def H1 : Prop :=
  let commonChart (X Y : Type) [CommRing X] [CommRing Y] : Prop :=
    ∃ (x : X) (y : Y), x ≠ 0 ∧ y ≠ 0 ∧ Nonempty (Localization.Away x ≃+* Localization.Away y)
  ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.FiniteType ℤ A] (d : ℕ)
    (hd : ringKrullDim A = ((d+1)+1 : ℕ))
    (hu : ∀ m : MaximalSpectrum A, ringKrullDim (Localization.AtPrime m.asIdeal) = ((d+1)+1 : ℕ)),
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (s : ℤ), s ≠ 0 ∧
      ∃ Q : Polynomial (MvPolynomial (Fin (d+1)) (Localization.Away (s : NumberField.RingOfIntegers k))),
      let L := Localization.Away (s : NumberField.RingOfIntegers k)
      let B := AdjoinRoot Q
      Q.Monic ∧ IsDomain B ∧ @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) ∧
      ringKrullDim B = ((d+1)+1 : ℕ) ∧
      commonChart A B ∧
      ∃ (_ : Algebra L k), IsScalarTower (NumberField.RingOfIntegers k) L k ∧ IsFractionRing L k ∧
      ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (p : Fin d → Fin 3 → E),
        AlgebraicIndependent k (fun q : Fin d × Fin 3 => p q.1 q.2) ∧
        IntermediateField.adjoin k (Set.range fun q : Fin d × Fin 3 => p q.1 q.2) = ⊤ ∧
        Irreducible ((Polynomial.Bivariate.equivMvPolynomial E
          ((Q.map (MvPolynomial.map (algebraMap L k))).map
            (MvPolynomial.aeval (Fin.cons (Polynomial.X : Polynomial E) fun i =>
              Polynomial.C (p i 2 / p i 0) + Polynomial.C (p i 1 / p i 0) * Polynomial.X)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E)))

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 200000 in

end OMA.R_mo_361229_R1_H3_R1_H1_R1_H1_R1

namespace ProfiniteDomain.GeometryInterface
open NumberField Polynomial GenericLine Decomposition PointBounds
section

variable (h_number_ring_monic_quotient_dimensions : ∀ (K : Type) [Field K] [NumberField K]
    (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (P : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : NumberField.RingOfIntegers K))))
    (hP : P.Monic)
    [IsDomain (AdjoinRoot P)], let Q := AdjoinRoot P
    let D : WithBot ℕ∞ := (d+1 : ℕ)
    (∀ m : MaximalSpectrum Q, ringKrullDim (Stalk m) = D) ∧ ringKrullDim Q = D ∧
      ∀ x : Q, x ≠ 0 → (∀ m : MaximalSpectrum (Localization.Away x), ringKrullDim (Stalk m) = D) ∧
        ringKrullDim (Localization.Away x) = D)

variable (h_dimension_eq_of_common_principal_open : ∀ {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B]
    (a : A) (ha : a ≠ 0) (b : B) (hb : b ≠ 0) (e : Localization.Away a ≃+* Localization.Away b)
    (hdA : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ringKrullDim A)
    (d : WithBot ℕ∞) (hdB : ∀ m : MaximalSpectrum B, ringKrullDim (Stalk m) = d), ringKrullDim A = d)

variable (h_numberField_constants_of_finiteType_int : ∀ (A K : Type) [CommRing A] [IsDomain A] [Field K] [CharZero K]
    [Algebra A K] [IsFractionRing A K] [Algebra.FiniteType ℤ A], NumberField (algebraicClosure ℚ K))

variable (h_exists_arithmetic_primitive_model_with_generic_plane : ∀ (A K : Type)
    [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A] [Field K] [CharZero K]
    [Algebra A K] [IsFractionRing A K] (hn : ¬ NumberField K), let k := algebraicClosure ℚ K
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Irreducible ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E))))

variable (h_not_number_field_of_uniform_dimension : ∀ (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] (d : ℕ),
    (∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ((d+1)+1 : ℕ)) → ¬ NumberField (FractionRing A))

include h_not_number_field_of_uniform_dimension h_number_ring_monic_quotient_dimensions h_dimension_eq_of_common_principal_open h_numberField_constants_of_finiteType_int h_exists_arithmetic_primitive_model_with_generic_plane in
theorem checked_geometry_interface : OMA.R_mo_361229_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro A _ _ _ _ d hd hu
  let K := FractionRing A
  let k := algebraicClosure ℚ K
  have hn := h_not_number_field_of_uniform_dimension A d hu
  letI : NumberField k := h_numberField_constants_of_finiteType_int A K
  obtain ⟨n,t,y,P,_,hP,hker,_,hgen,E,_,_,p,hind,hpar,habs⟩ :=
    h_exists_arithmetic_primitive_model_with_generic_plane A K hn
  obtain ⟨s,hs,Q,hQ,hmap⟩ := ArithmeticSpecialization.exists_monic_model_over_integer_open k P hP
  let O := RingOfIntegers k
  let L := Localization.Away (s : O)
  let ρ := Spreading.awayToFraction O k (s : O) hs
  letI : IsDomain L := IsLocalization.Away.isDomain _ hs
  letI hLalg : Algebra L k := ρ.toRingHom.toAlgebra
  letI hLtower : IsScalarTower O L k := IsScalarTower.of_algebraMap_eq fun x => (ρ.commutes x).symm
  letI hLfrac : IsFractionRing L k := IsFractionRing.isFractionRing_of_isLocalization
    (Submonoid.powers (s : O)) L k (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  have hp : Q.map (MvPolynomial.map (algebraMap L k)) = P := hmap
  let V := MvPolynomial (Fin (n+1)) L
  let B := AdjoinRoot Q
  obtain ⟨hdom,α,hfrac⟩ := Spreading.fraction_field_of_primitive_monic_lift L k K t y Q hQ
    (fun f => by rw [hp]; exact hker f) hgen
  letI : IsDomain B := hdom
  letI : Algebra B K := α
  letI : IsFractionRing B K := hfrac
  letI hftB : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) :=
    number_ring_monic_adjoinRoot_int_finiteType k s (n+1) Q hQ
  obtain ⟨a,b,ha,hb,⟨e⟩⟩ := Spreading.common_integer_principal_open_of_same_fraction_field A B K
  have hs' : s ≠ 0 := fun hz => hs (by rw [hz, Int.cast_zero])
  obtain ⟨hcl,hdB,_⟩ := h_number_ring_monic_quotient_dimensions k s hs' (n+1) Q hQ
  have heq := h_dimension_eq_of_common_principal_open a ha b hb e
    (fun m => (hu m).trans hd.symm) (((n+1)+1 : ℕ) : WithBot ℕ∞) hcl
  have hnat : ((d+1)+1 : ℕ) = (n+1)+1 := by exact_mod_cast (hd.symm.trans heq)
  have hd' : d = n := by omega
  subst d
  refine ⟨k, inferInstance, inferInstance, s, hs', Q, hQ, hdom,
    hftB, hdB, ⟨a,b,ha,hb,⟨e⟩⟩, hLalg, hLtower, hLfrac,
    E, inferInstance, inferInstance, p, hind, hpar, ?_⟩
  rw [hp]
  exact habs


end
end ProfiniteDomain.GeometryInterface
#print axioms ProfiniteDomain.GeometryInterface.checked_geometry_interface
