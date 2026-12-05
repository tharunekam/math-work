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
