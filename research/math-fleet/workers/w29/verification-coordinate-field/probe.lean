import OMAStatements.S_mo_361229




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




set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
#print axioms ProfiniteDomain.ArithmeticSpecialization.exists_integer_open_containing_coefficients
#print axioms ProfiniteDomain.ArithmeticSpecialization.exists_monic_model_over_integer_open
