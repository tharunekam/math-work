
namespace ProfiniteDomain.GenericLine
open Polynomial

universe w

/-- Mapping coefficients commutes with the bivariate coordinate identification. -/
theorem map_planePolynomial {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (p : A[X][X]) :
    (Bivariate.equivMvPolynomial A p).map ψ =
      Bivariate.equivMvPolynomial B (p.map (mapRingHom ψ)) := by
  have h : (MvPolynomial.map ψ).comp (Bivariate.equivMvPolynomial A).toRingEquiv.toRingHom =
      (Bivariate.equivMvPolynomial B).toRingEquiv.toRingHom.comp
        (mapRingHom (mapRingHom ψ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      induction a using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
      | monomial n a => simp [← C_mul_X_pow_eq_monomial]
    · simp
  exact RingHom.congr_fun h p

theorem totalDegree_map_le {A B σ : Type*} [CommSemiring A] [CommSemiring B]
    (ψ : A →+* B) (p : MvPolynomial σ A) :
    (p.map ψ).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset ψ p)

/-- The generic polynomial coordinates satisfy their literal scaled-line equation. -/
theorem genericLinePolynomialCoordinates_scaled
    {E : Type*} [Field E] {n : ℕ} (p : Fin n → Fin 3 → E)
    (hp : ∀ i, p i 0 ≠ 0) (i : Fin n) :
    C (p i 0) * genericLinePolynomialCoordinates p i.succ =
      C (p i 2) + C (p i 1) * X := by
  have ha : p i 0 * (p i 2 / p i 0) = p i 2 := by
    field_simp [hp i]
  have hb : p i 0 * (p i 1 / p i 0) = p i 1 := by
    field_simp [hp i]
  simp only [genericLinePolynomialCoordinates, Fin.cons_succ, mul_add, ← mul_assoc,
    ← C_mul, ha, hb]

/-- A single nonzero coefficient-ring element excludes all bad specializations of
the entire generic line equation. The degree bound is uniform over every target
field and every specialization of the parameter ring. -/
theorem exists_away_genericLine_absolutelyIrreducible
    {k D E : Type*} [CommRing k] [CommRing D] [IsDomain D] [Algebra k D]
    [Field E] [Algebra k E] [Algebra D E] [IsScalarTower k D E] [IsFractionRing D E]
    {n : ℕ} (p : Fin n → Fin 3 → D) (hp : ∀ i, p i 0 ≠ 0)
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k))
    (habs : Irreducible
      ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval
          (genericLinePolynomialCoordinates (fun i j => algebraMap D E (p i j)))).toRingHom)).map
            (algebraMap E (AlgebraicClosure E)))) :
    ∃ B : D, B ≠ 0 ∧ ∃ d : ℕ,
      ∀ (F : Type w) [Field F] [Algebra k F] (φ : D →ₐ[k] F),
        φ B ≠ 0 → (∀ i, φ (p i 0) ≠ 0) →
          let R := Bivariate.equivMvPolynomial F
            (P.map (MvPolynomial.aeval
              (genericLinePolynomialCoordinates (fun i j => φ (p i j)))).toRingHom)
          R.totalDegree ≤ d ∧
            Irreducible (R.map (algebraMap F (AlgebraicClosure F))) := by
  classical
  let Λ := genericLinePolynomialCoordinates (fun i j => algebraMap D E (p i j))
  let Z : Finset E := Finset.univ.biUnion fun i => (Λ i).coeffs
  obtain ⟨⟨Δ, hΔ⟩, hZ⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors D) Z
  have hΔ0 : Δ ≠ 0 := nonZeroDivisors.ne_zero hΔ
  have hΔE : algebraMap D E Δ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hΔ
  let S := Localization.Away Δ
  letI : Algebra S E :=
    (IsLocalization.Away.lift Δ (isUnit_iff_ne_zero.mpr hΔE)).toAlgebra
  haveI : IsScalarTower D S E := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq Δ (isUnit_iff_ne_zero.mpr hΔE) a).symm
  have hpow : Submonoid.powers Δ ≤ nonZeroDivisors D :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hΔ0
  haveI : IsFractionRing S E :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers Δ) S E hpow
  haveI : IsDomain S := IsLocalization.isDomain_localization hpow
  have hinj : Function.Injective (algebraMap S E) := IsFractionRing.injective S E
  have hZS : ∀ a ∈ Z, a ∈ Set.range (algebraMap S E) := by
    intro a ha
    obtain ⟨r, hr⟩ := hZ a ha
    refine ⟨IsLocalization.mk' S r
      (⟨Δ, 1, pow_one Δ⟩ : Submonoid.powers Δ), ?_⟩
    show IsLocalization.lift _ _ = a
    rw [IsLocalization.lift_mk'_spec, hr, Algebra.smul_def]
  have hΛS : ∀ i, ∃ q : Polynomial S, q.map (algebraMap S E) = Λ i := by
    intro i
    refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun m => ?_)
    by_cases hm : (Λ i).coeff m = 0
    · rw [hm]
      exact ⟨0, map_zero _⟩
    · exact hZS _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, coeff_mem_coeffs hm⟩)
  choose ΛS hΛS using hΛS
  haveI : IsScalarTower k S E := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k D S, ← IsScalarTower.algebraMap_apply D S E,
      ← IsScalarTower.algebraMap_apply k D E]
  let lamS : MvPolynomial (Fin (n + 1)) k →ₐ[k] Polynomial S := MvPolynomial.aeval ΛS
  have hlam :
      (mapRingHom (algebraMap S E)).comp lamS.toRingHom =
        (MvPolynomial.aeval Λ).toRingHom := by
    have h : (Polynomial.mapAlgHom (IsScalarTower.toAlgHom k S E)).comp lamS =
        MvPolynomial.aeval Λ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [lamS, hΛS]
    exact congrArg AlgHom.toRingHom h
  let RS := Bivariate.equivMvPolynomial S (P.map lamS.toRingHom)
  have hRS : RS.map (algebraMap S E) =
      Bivariate.equivMvPolynomial E (P.map (MvPolynomial.aeval Λ).toRingHom) := by
    dsimp only [RS]
    rw [map_planePolynomial, Polynomial.map_map, hlam]
  have hΛzero : ΛS 0 = X := by
    apply Polynomial.map_injective (algebraMap S E) hinj
    rw [hΛS]
    simp [Λ, genericLinePolynomialCoordinates]
  have hΛscaled (i : Fin n) :
      C (algebraMap D S (p i 0)) * ΛS i.succ =
        C (algebraMap D S (p i 2)) + C (algebraMap D S (p i 1)) * X := by
    apply Polynomial.map_injective (algebraMap S E) hinj
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
      hΛS, ← IsScalarTower.algebraMap_apply D S E]
    have hpE (j : Fin n) : algebraMap D E (p j 0) ≠ 0 := by
      intro h
      exact hp j ((IsFractionRing.injective D E) (h.trans (map_zero _).symm))
    exact genericLinePolynomialCoordinates_scaled (E := E) (n := n)
      (fun i j => algebraMap D E (p i j)) hpE i
  obtain ⟨f, hf0, hf⟩ := MvPolynomial.exists_away_irreducible_map.{_, _, _, _, w}
    S E (AlgebraicClosure E) (Fin 2) RS (by
      rwa [← MvPolynomial.map_map, hRS])
  obtain ⟨⟨f₀, sf⟩, hf₀⟩ := IsLocalization.mk'_surjective (Submonoid.powers Δ) f
  change IsLocalization.mk' S f₀ sf = f at hf₀
  have hf₀0 : f₀ ≠ 0 := by
    intro h
    subst f₀
    simp only [IsLocalization.mk'_zero] at hf₀
    exact hf0 hf₀.symm
  refine ⟨Δ * f₀, mul_ne_zero hΔ0 hf₀0, RS.totalDegree, fun F _ _ φ hφ hden => ?_⟩
  obtain ⟨hφΔ, hφf⟩ := mul_ne_zero_iff.mp (show φ Δ * φ f₀ ≠ 0 by rwa [← map_mul])
  let φS : S →ₐ[k] F :=
    IsLocalization.Away.liftAlgHom Δ (f := φ) (isUnit_iff_ne_zero.mpr hφΔ)
  have hφS (a : D) : φS (algebraMap D S a) = φ a := by
    exact IsLocalization.Away.lift_eq Δ (isUnit_iff_ne_zero.mpr hφΔ) a
  have hφSf : φS f ≠ 0 := by
    intro h
    have hh : φ f₀ = φ sf * φS (IsLocalization.mk' S f₀ sf) :=
      (IsLocalization.lift_mk'_spec _ _ _ _).mp rfl
    rw [hf₀, h, mul_zero] at hh
    exact hφf hh
  have hΛF : ∀ i, (ΛS i).map φS.toRingHom =
      genericLinePolynomialCoordinates (fun i j => φ (p i j)) i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hΛzero]
      simp [genericLinePolynomialCoordinates]
    · apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (hden j))
      have hh := congrArg (Polynomial.map φS.toRingHom) (hΛscaled j)
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_X] at hh
      change C (φS (algebraMap D S (p j 0))) * (ΛS j.succ).map φS.toRingHom =
        C (φS (algebraMap D S (p j 2))) + C (φS (algebraMap D S (p j 1))) * X at hh
      simp only [hφS] at hh
      rw [hh]
      exact (genericLinePolynomialCoordinates_scaled (E := F) (n := n)
        (fun i j => φ (p i j)) hden j).symm
  have hlamF :
      (mapRingHom φS.toRingHom).comp lamS.toRingHom =
        (MvPolynomial.aeval
          (genericLinePolynomialCoordinates (fun i j => φ (p i j)))).toRingHom := by
    have h : (Polynomial.mapAlgHom φS).comp lamS =
        MvPolynomial.aeval
          (genericLinePolynomialCoordinates (fun i j => φ (p i j))) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa only [AlgHom.comp_apply, lamS, MvPolynomial.aeval_X,
        Polynomial.coe_mapAlgHom, AlgHom.toRingHom_eq_coe] using hΛF i
    exact congrArg AlgHom.toRingHom h
  have hRF : RS.map φS.toRingHom =
      Bivariate.equivMvPolynomial F
        (P.map (MvPolynomial.aeval
          (genericLinePolynomialCoordinates (fun i j => φ (p i j)))).toRingHom) := by
    dsimp only [RS]
    rw [map_planePolynomial, Polynomial.map_map, hlamF]
  refine ⟨by rw [← hRF]; exact totalDegree_map_le _ _, ?_⟩
  have hunit : IsUnit ((algebraMap F (AlgebraicClosure F)).comp φS.toRingHom f) :=
    isUnit_iff_ne_zero.mpr (by simpa using hφSf)
  have hi := hf (AlgebraicClosure F) (IsLocalization.Away.lift f hunit)
  rw [IsLocalization.Away.lift_comp, ← MvPolynomial.map_map, hRF] at hi
  exact hi

end ProfiniteDomain.GenericLine
