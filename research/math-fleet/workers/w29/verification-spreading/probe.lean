import OMAStatements.S_mo_361229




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
#print axioms ProfiniteDomain.ArithmeticSpecialization.preserve_nonzero_localized_coefficient
#print axioms ProfiniteDomain.ArithmeticSpecialization.preserve_nonzero_localized_polynomial
