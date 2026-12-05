namespace ProfiniteDomain.ArithmeticSpecialization

open NumberField

/-- Every nonzero coefficient in a principal open of a number ring stays nonzero
under all field specializations away from one rational integer. -/
theorem preserve_nonzero_localized_coefficient (K : Type*) [Field K] [NumberField K]
    (s : RingOfIntegers K) (c : Localization.Away s) (hc : c ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ (F : Type*) [Field F] (φ : Localization.Away s →+* F),
      (z : F) ≠ 0 → φ c ≠ 0 := by
  let O := RingOfIntegers K
  let L := Localization.Away s
  obtain ⟨⟨a, u⟩, ha⟩ := IsLocalization.surj (Submonoid.powers s) c
  have ha0 : a ≠ 0 := by
    intro h
    have hu := IsLocalization.map_units L u
    apply hc
    exact hu.mul_left_inj.mp (by simpa only [h, map_zero, zero_mul] using ha)
  obtain ⟨z, hz, hd⟩ := exists_nonzero_integer_multiple K a ha0
  refine ⟨z, hz, fun F _ φ hF hcF => ?_⟩
  have h := congrArg φ ha
  apply map_ne_zero_of_dvd_integer K a z hd F (φ.comp (algebraMap O L)) hF
  change φ (algebraMap O L a) = 0
  simpa only [map_mul, hcF, zero_mul] using h.symm

/-- Clearing one nonzero coefficient keeps the whole exceptional-locus polynomial
nonzero over every remaining finite residue field, uniformly in the chosen map. -/
theorem preserve_nonzero_localized_polynomial (K : Type*) [Field K] [NumberField K]
    (s : RingOfIntegers K) {ι : Type*} (B : MvPolynomial ι (Localization.Away s)) (hB : B ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ (F : Type*) [Field F] (φ : Localization.Away s →+* F),
      (z : F) ≠ 0 → B.map φ ≠ 0 := by
  classical
  obtain ⟨m,hm⟩ : ∃ m, B.coeff m ≠ 0 := by
    by_contra! h
    exact hB (MvPolynomial.ext B 0 fun m => by simpa only [MvPolynomial.coeff_zero] using h m)
  obtain ⟨z,hz,hkeep⟩ := preserve_nonzero_localized_coefficient K s (B.coeff m) hm
  refine ⟨z,hz, fun F _ φ hf hzero => ?_⟩
  apply hkeep F φ hf
  simpa only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] using congrArg (MvPolynomial.coeff m) hzero

end ProfiniteDomain.ArithmeticSpecialization
