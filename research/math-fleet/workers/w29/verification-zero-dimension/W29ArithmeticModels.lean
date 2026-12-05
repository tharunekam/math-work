import W29ArithmeticMass

namespace ProfiniteDomain.Spreading

noncomputable def integerOpenCongr {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (w : ℤ) : Localization.Away (w : A) ≃+* Localization.Away (w : B) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (w : A))
    (T := Submonoid.powers (w : B)) _ _ e (by
      calc
        _ = Submonoid.powers (e.toMonoidHom (w : A)) :=
          Submonoid.map_powers e.toMonoidHom (w : A)
        _ = _ := congrArg Submonoid.powers
          ((show e.toMonoidHom (w : A) = e (w : A) from rfl).trans (map_intCast e w)))

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.PointBounds

open Polynomial
universe u

/-- The exceptional-locus error O(1/q) may be absorbed into the curve error
O(1/sqrt q) with a constant independent of the characteristic. -/
theorem sqrt_error_uniform {q C D : ℝ} (hq : 2 ≤ q) (hD : 0 ≤ D) :
    C / Real.sqrt q + D / (q - 1) ≤ (C + 2*D) * q ^ (-(1/2 : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqle : Real.sqrt q ≤ q := by
    nlinarith [Real.sq_sqrt hq0.le, Real.sqrt_nonneg q, sq_nonneg (Real.sqrt q - 1)]
  have hdiv : D / (q - 1) ≤ (2 * D) / Real.sqrt q := by
    apply (div_le_div_iff₀ (by linarith : 0 < q - 1) hsq).mpr
    have hm := mul_le_mul_of_nonneg_left (show Real.sqrt q ≤ 2*(q-1) by linarith) hD
    linarith [show (2*D)*(q-1) = D*(2*(q-1)) by ring]
  rw [Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, add_div]
  exact add_le_add le_rfl hdiv

/-- One square-root bound covers every finite residue characteristic and every
monic polynomial family with the given degree and exceptional-locus bounds.
The bound is uniform even as the field and the polynomial vary together. -/
theorem uniform_monic_incidence_sqrt_error (d : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ)
      (P : Polynomial (MvPolynomial (Fin (n + 1)) F)) (hP : P.Monic)
      (B : MvPolynomial (Fin n × Fin 3) F) (hB : B ≠ 0),
      ((P.natDegree + 1 : ℕ) : ℝ) * (∑ i, (B.degreeOf i : ℝ)) ≤ H →
      (∀ (c : Fin n → Fˣ) (a b : Fin n → F),
        MvPolynomial.eval₂ (algebraMap F F) (scaledParameterVector (c, a, b)) B ≠ 0 →
        (scaledLinePlanePolynomial P c a b).totalDegree ≤ d ∧
        Irreducible ((scaledLinePlanePolynomial P c a b).map (algebraMap F (AlgebraicClosure F)))) →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {P}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  obtain ⟨L, hL, curve⟩ := exists_scaledLineFiber_error_of_absolutelyIrreducible.{u} d
  refine ⟨L+2*H, by linarith, ?_⟩
  intro F _ _ n P hP B hB complexity good
  rw [card_hypersurface_quotient_hom_eq_zeroSet]
  have q2 : (2 : ℝ) ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have main := monic_hypersurface_relative_error_of_scaled_lines (F := F) P hP B hB L hL
    (fun c a b hg => curve F F n P c a b (good c a b hg).1 (good c a b hg).2)
  exact main.trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_right complexity (by linarith : 0 ≤ (Nat.card F : ℝ) - 1))).trans
    (sqrt_error_uniform q2 hH))

end ProfiniteDomain.PointBounds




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

namespace ProfiniteDomain.PointBounds

open Polynomial NumberField ProfiniteDomain.GenericLine
open scoped Classical

/-- Evaluating polynomial coordinates after coefficient reduction agrees with
evaluation in the coefficient tower, even when reduction changes characteristic. -/
theorem aeval_comp_scalar_map {O F T σ : Type*} [CommRing O] [Field F] [CommRing T]
    [Algebra O F] [Algebra F T] [Algebra O T] [IsScalarTower O F T] (v : σ → T) :
    ((MvPolynomial.aeval v : MvPolynomial σ F →ₐ[F] T).toRingHom.comp
      (MvPolynomial.map (algebraMap O F))) =
      (MvPolynomial.aeval v : MvPolynomial σ O →ₐ[O] T).toRingHom := by
  apply RingHom.ext
  intro x
  change MvPolynomial.aeval v (MvPolynomial.map (algebraMap O F) x) = MvPolynomial.aeval v x
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq O F T]

/-- A monic model over a domain admitting integer control of specialization has uniform square-root point error. -/
theorem monic_model_sqrt_bound_of_specialization
    (O : Type) [CommRing O] [IsDomain O] {n : ℕ}
    (keep : ∀ (B : MvPolynomial (Fin n × Fin 3) O), B ≠ 0 → ∃ z : ℤ, z ≠ 0 ∧
      ∀ (F : Type) [Field F] (φ : O →+* F), (z : F) ≠ 0 → B.map φ ≠ 0)
    (P : Polynomial (MvPolynomial (Fin (n+1)) O)) (hP : P.Monic)
    (E : Type) [Field E] [Algebra O E]
    [Algebra (MvPolynomial (Fin n × Fin 3) O) E]
    [IsScalarTower O (MvPolynomial (Fin n × Fin 3) O) E]
    [IsFractionRing (MvPolynomial (Fin n × Fin 3) O) E]
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates
        (fun i j => algebraMap (MvPolynomial (Fin n × Fin 3) O) E
          (MvPolynomial.X (i,j))))).toRingHom)).map (algebraMap E (AlgebraicClosure E)))) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra O F], (z : F) ≠ 0 →
      let P' := P.map (MvPolynomial.map (algebraMap O F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {P'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  classical
  let D := MvPolynomial (Fin n × Fin 3) O
  let Xp (i : Fin n) (j : Fin 3) : D := MvPolynomial.X (i,j)
  obtain ⟨B, hB, d, hs⟩ := exists_away_genericLine_absolutelyIrreducible (E := E) Xp
    (fun i => MvPolynomial.X_ne_zero (i,0)) P habs
  obtain ⟨z, hz, hred⟩ := keep B hB
  let H : ℝ := (P.natDegree + 1 : ℕ) * (∑ _i : Fin n × Fin 3, (B.totalDegree : ℝ))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨C, hC, hcount⟩ := uniform_monic_incidence_sqrt_error d H hH
  refine ⟨z, hz, C, hC, ?_⟩
  intro F _ _ _ hzF
  let φ := algebraMap O F
  let P' := P.map (MvPolynomial.map φ)
  let B' := B.map φ
  apply hcount F n P' (hP.map _) B' (hred F φ hzF)
  · apply mul_le_mul _ _ (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact_mod_cast Nat.add_le_add_right (Polynomial.natDegree_map_le (p := P) (f := MvPolynomial.map φ)) 1
    · apply Finset.sum_le_sum
      intro i _
      exact_mod_cast (B'.degreeOf_le_totalDegree i).trans (totalDegree_map_le φ B)
  · intro c a b hgood
    let v := scaledParameterVector (c,a,b)
    let ev : D →ₐ[O] F := MvPolynomial.aeval v
    have heval (i : Fin n) (j : Fin 3) : ev (Xp i j) = v (i,j) := MvPolynomial.aeval_X v (i,j)
    have hden (i : Fin n) : ev (Xp i 0) ≠ 0 := by
      rw [heval]
      simpa [v, scaledParameterVector] using (c i).ne_zero
    have hnonzero : ev B ≠ 0 := by
      change MvPolynomial.eval₂ (algebraMap O F) v B ≠ 0
      simpa [v, B', φ, MvPolynomial.eval₂_map] using hgood
    have h := hs F ev hnonzero hden
    simp only [heval] at h
    let coords := genericLinePolynomialCoordinates (fun i j => v (i,j))
    have eqn : scaledLinePlanePolynomial P' c a b =
        Bivariate.equivMvPolynomial F (P.map (MvPolynomial.aeval coords).toRingHom) := by
      change Bivariate.equivMvPolynomial F ((P.map (MvPolynomial.map φ)).map
        (MvPolynomial.aeval coords).toRingHom) = _
      rw [Polynomial.map_map, aeval_comp_scalar_map (O := O) (F := F)]
    rw [eqn]
    exact h

/-- Quantitative point estimate for an integral model over a number ring. -/
theorem number_field_monic_model_sqrt_bound
    (K : Type) [Field K] [NumberField K] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n+1)) (RingOfIntegers K))) (hP : P.Monic)
    (E : Type) [Field E] [Algebra (RingOfIntegers K) E]
    [Algebra (MvPolynomial (Fin n × Fin 3) (RingOfIntegers K)) E]
    [IsScalarTower (RingOfIntegers K) (MvPolynomial (Fin n × Fin 3) (RingOfIntegers K)) E]
    [IsFractionRing (MvPolynomial (Fin n × Fin 3) (RingOfIntegers K)) E]
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates
        (fun i j => algebraMap (MvPolynomial (Fin n × Fin 3) (RingOfIntegers K)) E
          (MvPolynomial.X (i,j))))).toRingHom)).map (algebraMap E (AlgebraicClosure E)))) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra (RingOfIntegers K) F], (z : F) ≠ 0 →
      let P' := P.map (MvPolynomial.map (algebraMap (RingOfIntegers K) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {P'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  exact monic_model_sqrt_bound_of_specialization (RingOfIntegers K)
    (fun B hB => ArithmeticSpecialization.exists_integer_preserving_polynomial_nonzero K B hB) P hP E habs

/-- Quantitative point estimate after choosing a principal open of the number ring for coefficients. -/
theorem localized_number_field_monic_sqrt_bound
    (K : Type) [Field K] [NumberField K] (s : RingOfIntegers K) (hs : s ≠ 0) {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n+1)) (Localization.Away s))) (hP : P.Monic)
    (E : Type) [Field E] [Algebra (Localization.Away s) E]
    [Algebra (MvPolynomial (Fin n × Fin 3) (Localization.Away s)) E]
    [IsScalarTower (Localization.Away s) (MvPolynomial (Fin n × Fin 3) (Localization.Away s)) E]
    [IsFractionRing (MvPolynomial (Fin n × Fin 3) (Localization.Away s)) E]
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates
        (fun i j => algebraMap (MvPolynomial (Fin n × Fin 3) (Localization.Away s)) E
          (MvPolynomial.X (i,j))))).toRingHom)).map (algebraMap E (AlgebraicClosure E)))) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away s) F], (z : F) ≠ 0 →
      let P' := P.map (MvPolynomial.map (algebraMap (Localization.Away s) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {P'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  letI : IsDomain (Localization.Away s) := IsLocalization.Away.isDomain _ hs
  exact monic_model_sqrt_bound_of_specialization (Localization.Away s)
    (fun B hB => ArithmeticSpecialization.preserve_nonzero_localized_polynomial K s B hB) P hP E habs

end ProfiniteDomain.PointBounds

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

namespace ProfiniteDomain.Spreading

open scoped nonZeroDivisors

/-- A fraction field of a localization at regular elements is a fraction field
of the original domain too, compatibly with the specified algebra maps. -/
theorem fraction_ring_before_localization (R S K : Type*) [CommRing R] [IsDomain R]
    [CommRing S] [Field K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    (M : Submonoid R) [IsLocalization M S] (hM : M ≤ R⁰) [IsFractionRing S K] :
    IsFractionRing R K := by
  let L := FractionRing R
  have hu (x : M) : IsUnit (algebraMap R L x) := IsLocalization.map_units L ⟨x.1, hM x.2⟩
  let j : S →+* L := IsLocalization.lift (M := M) hu
  letI : Algebra S L := j.toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.lift_eq (M := M) hu x).symm
  letI : IsFractionRing S L := IsFractionRing.isFractionRing_of_isLocalization M S L hM
  let e : L ≃ₐ[S] K := IsLocalization.algEquiv S⁰ L K
  exact IsFractionRing.of_algEquiv (e.restrictScalars R)

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- The generic parameter field over the number field is also the fraction field
of the integral parameter ring. This permits spreading Bertini over all residual
characteristics using the original integral equation. -/
theorem fraction_ring_of_integral_parameters
    (O k E : Type*) [CommRing O] [IsDomain O] [Field k] [Field E] [Algebra O k]
    [IsFractionRing O k] (ι : Type*) [Algebra (MvPolynomial ι k) E]
    [Algebra (MvPolynomial ι O) E] [IsScalarTower (MvPolynomial ι O) (MvPolynomial ι k) E]
    [IsFractionRing (MvPolynomial ι k) E] :
    IsFractionRing (MvPolynomial ι O) E := by
  apply fraction_ring_before_localization (MvPolynomial ι O) (MvPolynomial ι k) E
    ((nonZeroDivisors O).map (MvPolynomial.C (σ := ι)))
  rintro x ⟨a, ha, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (MvPolynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero ha))

end

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.PointBounds

open Polynomial ProfiniteDomain.GenericLine

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Move the generic plane condition on the original number-field equation to
its actual integral equation and its polynomial ring of Bertini parameters. -/
theorem sqrt_bound_of_integral_primitive_bertini_data
    (O k E : Type) [CommRing O] [IsDomain O] [Field k] [Field E]
    [Algebra O k] [IsFractionRing O k] [Algebra k E] {n : ℕ}
    (keep : ∀ (B : MvPolynomial (Fin n × Fin 3) O), B ≠ 0 → ∃ z : ℤ, z ≠ 0 ∧
      ∀ (F : Type) [Field F] (φ : O →+* F), (z : F) ≠ 0 → B.map φ ≠ 0)
    (Q : Polynomial (MvPolynomial (Fin (n+1)) O)) (hQ : Q.Monic) (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun i : Fin n × Fin 3 => p i.1 i.2))
    (hgen : IntermediateField.adjoin k (Set.range fun i : Fin n × Fin 3 => p i.1 i.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      ((Q.map (MvPolynomial.map (algebraMap O k))).map
        (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E)))) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra O F], (z : F) ≠ 0 →
      let Q' := Q.map (MvPolynomial.map (algebraMap O F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  let D := MvPolynomial (Fin n × Fin 3) O
  let V := MvPolynomial (Fin n × Fin 3) k
  let ev : V →ₐ[k] E := MvPolynomial.aeval fun i => p i.1 i.2
  letI : Algebra V E := ev.toRingHom.toAlgebra
  letI : IsScalarTower k V E := IsScalarTower.of_algebraMap_eq fun c => (ev.commutes c).symm
  let e : FractionRing V ≃ₐ[k] E :=
    (hind.aevalEquivField.trans (IntermediateField.equivOfEq hgen)).trans IntermediateField.topEquiv
  let eV : FractionRing V ≃ₐ[V] E :=
    { e.toRingEquiv with commutes' := fun a => hind.aevalEquivField_algebraMap_apply_coe a }
  letI : IsFractionRing V E := IsFractionRing.of_algEquiv eV
  letI : Algebra D E := (ev.toRingHom.comp (algebraMap D V)).toAlgebra
  letI : IsScalarTower D V E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsFractionRing D E := Spreading.fraction_ring_of_integral_parameters O k E _
  letI : Algebra O E := ((algebraMap k E).comp (algebraMap O k)).toAlgebra
  letI : IsScalarTower O k E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower O D E := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k E (algebraMap O k x) = ev (MvPolynomial.map (algebraMap O k) (MvPolynomial.C x))
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ev.commutes]
  have hparam : (fun i j => algebraMap D E (MvPolynomial.X (i,j))) = p := by
    funext i j
    change ev (MvPolynomial.map (algebraMap O k) (MvPolynomial.X (i,j))) = _
    rw [MvPolynomial.map_X]
    exact MvPolynomial.aeval_X (fun i : Fin n × Fin 3 => p i.1 i.2) (i,j)
  apply monic_model_sqrt_bound_of_specialization O keep Q hQ E
  rw [hparam]
  have ePoly : IsScalarTower O k E[X] := IsScalarTower.of_algebraMap_eq fun x => by
    change C ((algebraMap k E) ((algebraMap O k) x)) = _
    rfl
  simpa only [Polynomial.map_map, aeval_comp_scalar_map (O := O) (F := k)] using habs

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open NumberField Polynomial ProfiniteDomain.GenericLine

/-- A primitive Bertini equation for an arithmetic function field gives an
integral monic model that simultaneously realizes its fraction field and has
uniform square-root point error in good residue characteristics. -/
theorem exists_integral_bertini_model_of_primitive_data
    (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] {n : ℕ}
    (t : Fin (n+1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n+1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (E : Type) [Field E] [Algebra k E] (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun i : Fin n × Fin 3 => p i.1 i.2))
    (hpar : IntermediateField.adjoin k (Set.range fun i : Fin n × Fin 3 => p i.1 i.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E)))) :
    ∃ (s : ℤ), s ≠ 0 ∧
      ∃ Q : Polynomial (MvPolynomial (Fin (n+1)) (Localization.Away (s : RingOfIntegers k))),
      let O := Localization.Away (s : RingOfIntegers k)
      let A := AdjoinRoot Q
      Q.Monic ∧ IsDomain A ∧ (∃ α : Algebra A K, @IsFractionRing A _ K _ α) ∧
      ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (F : Type) [Field F] [Fintype F] [Algebra O F], (z : F) ≠ 0 →
        let Q' := Q.map (MvPolynomial.map (algebraMap O F))
        |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
          (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  obtain ⟨s,hs,Q,hQ,heq⟩ := ArithmeticSpecialization.exists_monic_model_over_integer_open k P hP
  let R := RingOfIntegers k
  let O := Localization.Away (s : R)
  let ρ := Spreading.awayToFraction R k (s : R) hs
  letI : IsDomain O := IsLocalization.Away.isDomain _ hs
  letI : Algebra O k := ρ.toRingHom.toAlgebra
  letI : IsScalarTower R O k := IsScalarTower.of_algebraMap_eq fun x => (ρ.commutes x).symm
  letI : IsFractionRing O k := IsFractionRing.isFractionRing_of_isLocalization
    (Submonoid.powers (s : R)) O k (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  have hp : Q.map (MvPolynomial.map (algebraMap O k)) = P := heq
  obtain ⟨hdom, hfrac⟩ := Spreading.fraction_field_of_primitive_monic_lift O k K t y Q hQ
    (fun f => by rw [hp]; exact hker f) hgen
  refine ⟨s, fun h => hs (by rw [h, Int.cast_zero]), Q,hQ,hdom,hfrac,?_⟩
  apply sqrt_bound_of_integral_primitive_bertini_data O k E
    (fun B hB => ArithmeticSpecialization.preserve_nonzero_localized_polynomial k (s : R) B hB)
    Q hQ p hind hpar
  rw [hp]
  exact habs

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

open Polynomial

/-- Actual points on the coefficient fiber are exactly points of the original algebra
over the selected coefficient map into the residue extension. -/
noncomputable def coefficient_fiber_points_equiv
    (O A F : Type*) [CommRing O] [CommRing A] [CommRing F] [Algebra O A]
    (p : Ideal O) [Algebra (O ⧸ p) F] [Algebra O F] [IsScalarTower O (O ⧸ p) F] :
    ((A ⧸ p.map (algebraMap O A)) →ₐ[O ⧸ p] F) ≃ (A →ₐ[O] F) := by
  let I := p.map (algebraMap O A)
  let restrict (g : (A ⧸ I) →ₐ[O ⧸ p] F) := (g.restrictScalars O).comp (Ideal.Quotient.mkₐ O I)
  have kills (f : A →ₐ[O] F) : I ≤ RingHom.ker f.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change f (algebraMap O A x) = 0
    rw [f.commutes, IsScalarTower.algebraMap_apply O (O ⧸ p) F]
    change algebraMap (O ⧸ p) F (Ideal.Quotient.mk p x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let lift (f : A →ₐ[O] F) : (A ⧸ I) →ₐ[O ⧸ p] F :=
    { (Ideal.Quotient.liftₐ I f (kills f)).toRingHom with
      commutes' := fun x => by
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
        change f (algebraMap O A r) = algebraMap (O ⧸ p) F (Ideal.Quotient.mk p r)
        rw [f.commutes, IsScalarTower.algebraMap_apply O (O ⧸ p) F] <;> rfl }
  exact { toFun := restrict, invFun := lift,
          left_inv := fun g => AlgHom.ext fun x => by
            obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
            rfl,
          right_inv := fun _ => AlgHom.ext fun _ => rfl }

/-- A coefficient specialization of a monic model has precisely the same points as
the integral model over that coefficient map. Monicity is not needed for this identity. -/
theorem monic_model_specialization_points (O F : Type*) [CommRing O] [Field F]
    [Algebra O F] {ι : Type*} (P : Polynomial (MvPolynomial ι O)) :
    Nat.card ((Polynomial (MvPolynomial ι O) ⧸ Ideal.span {P}) →ₐ[O] F) =
      Nat.card ((Polynomial (MvPolynomial ι F) ⧸ Ideal.span {P.map (MvPolynomial.map (algebraMap O F))}) →ₐ[F] F) := by
  rw [card_hypersurface_quotient_hom_eq_zeroSet, card_hypersurface_quotient_hom_eq_zeroSet]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  rw [Polynomial.eval₂_map]
  have e : (MvPolynomial.eval₂Hom (algebraMap F F) v.1).comp (MvPolynomial.map (algebraMap O F)) =
      MvPolynomial.eval₂Hom (algebraMap O F) v.1 := by
    apply RingHom.ext
    intro f
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_map_hom]
    rfl
  rw [e]

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

open Polynomial

/-- A monic equation gives a point bound in every characteristic, even on
exceptional fibers where geometric irreducibility can fail. -/
theorem monic_model_points_le (O F : Type*) [CommRing O] [Field F] [Finite F]
    [Algebra O F] (d : ℕ) (P : Polynomial (MvPolynomial (Fin d) O)) (hP : P.Monic) :
    Nat.card ((Polynomial (MvPolynomial (Fin d) O) ⧸ Ideal.span {P}) →ₐ[O] F) ≤
      P.natDegree * Nat.card F ^ d := by
  classical
  letI := Fintype.ofFinite F
  let ev (x : Fin d → F) := MvPolynomial.eval₂Hom (algebraMap O F) x
  let h (x : Fin d → F) := P.map (ev x)
  let T : Finset ((Fin d → F) × F) := Finset.univ.filter fun v => P.eval₂ (ev v.1) v.2 = 0
  have hsub : T ⊆ Finset.univ.biUnion (fun x : Fin d → F => {x} ×ˢ (h x).roots.toFinset) := by
    intro v hv
    apply Finset.mem_biUnion.mpr
    refine ⟨v.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, ?_⟩⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (hP.map (ev v.1)).ne_zero).mpr
    change (P.map (ev v.1)).eval v.2 = 0
    simpa only [Polynomial.eval_map] using (Finset.mem_filter.mp hv).2
  have bound : T.card ≤ (Finset.univ : Finset (Fin d → F)).card * P.natDegree := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro x _
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  rw [card_hypersurface_quotient_hom_eq_zeroSet, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card, mul_comm] using bound

end ProfiniteDomain.PointBounds


namespace ProfiniteDomain.PointBounds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

/-- The AdjoinRoot presentation and the literal principal ideal quotient have
the identical points over every coefficient ring mapping into the polynomial base. -/
def monic_model_quotient_points_equiv (O L F : Type*) [CommRing O] [CommRing L] [CommRing F]
    [Algebra O L] [Algebra O F] {ι : Type*} (Q : Polynomial (MvPolynomial ι L)) :
    (AdjoinRoot Q →ₐ[O] F) ≃ ((Polynomial (MvPolynomial ι L) ⧸ Ideal.span {Q}) →ₐ[O] F) := by
  first
  | exact Equiv.refl _
  | exact { toFun := fun f => { f.toRingHom with commutes' := f.commutes }
            invFun := fun f => { f.toRingHom with commutes' := f.commutes }
            left_inv := fun _ => AlgHom.ext fun _ => rfl
            right_inv := fun _ => AlgHom.ext fun _ => rfl }

/-- After extension of the coefficient map to a field, the count computed with
AdjoinRoot coincides with the count on the literal specialized hypersurface. -/
theorem adjoinRoot_specialization_points (L F : Type*) [CommRing L] [Field F] [Algebra L F]
    {ι : Type*} (Q : Polynomial (MvPolynomial ι L)) :
    Nat.card (AdjoinRoot Q →ₐ[L] F) = Nat.card ((Polynomial (MvPolynomial ι F) ⧸
      Ideal.span {Q.map (MvPolynomial.map (algebraMap L F))}) →ₐ[F] F) :=
  (Nat.card_congr (monic_model_quotient_points_equiv L L F Q)).trans
    (monic_model_specialization_points L F Q)

/-- All field-valued points obey the same monic degree bound in the
AdjoinRoot presentation. -/
theorem adjoinRoot_points_le (L F : Type*) [CommRing L] [Field F] [Finite F] [Algebra L F]
    (d : ℕ) (Q : Polynomial (MvPolynomial (Fin d) L)) (hQ : Q.Monic) :
    Nat.card (AdjoinRoot Q →ₐ[L] F) ≤ Q.natDegree * Nat.card F ^ d :=
  (Nat.card_congr (monic_model_quotient_points_equiv L L F Q)).le.trans
    (monic_model_points_le L F d Q hQ)

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A point commutes with all localized coefficients as soon as it commutes with
the old coefficients, by uniqueness of homomorphisms out of a localization. -/
noncomputable def localized_coefficient_hom_equiv
    (O L A F : Type*) [CommRing O] [CommRing L] [CommRing A] [CommRing F]
    [Algebra O L] [Algebra O A] [Algebra L A] [IsScalarTower O L A]
    [Algebra O F] [Algebra L F] [IsScalarTower O L F]
    (s : O) [IsLocalization.Away s L] : (A →ₐ[O] F) ≃ (A →ₐ[L] F) where
  toFun f := { f.toRingHom with
    commutes' := fun x => DFunLike.congr_fun
      ((IsLocalization.algHom_subsingleton (Submonoid.powers s)).elim
        (f.comp (IsScalarTower.toAlgHom O L A)) (IsScalarTower.toAlgHom O L F)) x }
  invFun f := f.restrictScalars O
  left_inv f := AlgHom.ext fun _ => rfl
  right_inv f := AlgHom.ext fun _ => rfl

/-- A prime dividing the coefficient denominator has no points on the model. -/
theorem no_points_of_localized_coefficient_zero
    (O L A F : Type*) [CommRing O] [CommRing L] [CommRing A] [Field F]
    [Algebra O L] [Algebra O A] [Algebra L A] [IsScalarTower O L A] [Algebra O F]
    (s : O) [IsLocalization.Away s L] (hs : algebraMap O F s = 0) : IsEmpty (A →ₐ[O] F) := by
  refine ⟨fun f => ?_⟩
  have hu := ((IsLocalization.Away.algebraMap_isUnit (S := L) s).map (algebraMap L A)).map f.toRingHom
  apply hu.ne_zero
  change f (algebraMap L A (algebraMap O L s)) = 0
  rw [← IsScalarTower.algebraMap_apply O L A, f.commutes, hs]

/-- The canonical coefficient algebra on a monic model, expressed over an
abstract coefficient ring so it can be instantiated without expanding a number ring. -/
noncomputable abbrev localized_monic_coefficient_algebra
    (O : Type*) [CommRing O] (s : O) {d : ℕ}
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away s))) :
    Algebra O (AdjoinRoot Q) := inferInstance

/-- The canonical algebra of localized coefficients on the same model. -/
noncomputable abbrev localized_monic_open_algebra
    (O : Type*) [CommRing O] (s : O) {d : ℕ}
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away s))) :
    Algebra (Localization.Away s) (AdjoinRoot Q) := inferInstance

/-- Both canonical coefficient actions commute through the specified localization. -/
theorem localized_monic_coefficient_tower
    (O : Type*) [CommRing O] (s : O) {d : ℕ}
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away s))) :
    IsScalarTower O (Localization.Away s) (AdjoinRoot Q) := inferInstance

/-- A monic model over an open of the base has degree-times-volume as upper
bound over every finite field on the original base, including excluded primes. -/
theorem monic_localized_model_points_le
    (O F : Type*) [CommRing O] [Field F] [Finite F] [Algebra O F] (s : O)
    (d : ℕ) (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away s))) (hQ : Q.Monic) :
    let L := Localization.Away s
    let A := AdjoinRoot Q
    Nat.card (A →ₐ[O] F) ≤ Q.natDegree * Nat.card F ^ d := by
  let L := Localization.Away s
  let A := AdjoinRoot Q
  by_cases h : algebraMap O F s = 0
  · letI := no_points_of_localized_coefficient_zero O L A F s h
    simp
  · let j : L →+* F := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr h)
    letI : Algebra L F := j.toAlgebra
    letI : IsScalarTower O L F := IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr h) x).symm
    apply (Nat.card_congr (localized_coefficient_hom_equiv O L A F s)).le.trans
    exact monic_model_points_le L F d Q hQ

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ArithmeticCoefficientFibers PointBounds


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- A uniform geometric estimate over a number ring gives the arithmetic
leading mass, with the integral algebra and its actual coefficient maps. -/
theorem actual_model_mass_of_residue_estimate
    (K A : Type) [Field K] [NumberField K] [CommRing A] [Algebra (RingOfIntegers K) A]
    [Algebra.FiniteType ℤ A] (d M : ℕ) (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (upper : ∀ (F : Type) [Field F] [Finite F] [Algebra (RingOfIntegers K) F],
      Nat.card (A →ₐ[RingOfIntegers K] F) ≤ M * Nat.card F ^ d)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (RingOfIntegers K) F], (z : F) ≠ 0 →
      |(Nat.card (A →ₐ[RingOfIntegers K] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤
        C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  classical
  let O := RingOfIntegers K
  let e := NumberFieldClosedPointMass.heightOneEquivMaximal K
  have fin : {p : HeightOneSpectrum O | (z : O) ∈ p.asIdeal}.Finite :=
    Set.Finite.preimage e.injective.injOn
      (NumberFieldClosedPointMass.finite_closed_points_of_dimension_one O (z : O) (Int.cast_ne_zero.mpr hz))
  let bad := fin.toFinset
  apply actual_mass_order_one_finite_exceptions K A d M C hC bad
    (fun _ => M) (fun _ _ => le_rfl)
  · intro p F _ _ _
    let k := O ⧸ p.asIdeal
    letI : Algebra O F := ((algebraMap k F).comp (Ideal.Quotient.mk p.asIdeal)).toAlgebra
    letI : IsScalarTower O k F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (Nat.card_congr (coefficient_fiber_points_equiv O A F p.asIdeal)).le.trans
      (upper F)
  · intro p hp
    let k := O ⧸ p.asIdeal
    letI : p.asIdeal.IsMaximal := p.isMaximal
    letI := Ideal.Quotient.field p.asIdeal
    letI : Fintype k := Fintype.ofFinite _
    have hzF : (z : k) ≠ 0 := by
      intro hh
      apply hp
      apply fin.mem_toFinset.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_intCast] using hh : Ideal.Quotient.mk p.asIdeal (z : O) = 0)
    have h := good k hzF
    have hc := Nat.card_congr (coefficient_fiber_points_equiv O A k p.asIdeal)
    change Nat.card (coefficientQuotientRing K A p →ₐ[k] k) = Nat.card (A →ₐ[O] k) at hc
    rw [hc]
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h

set_option maxHeartbeats 2000000 in
/-- For a monic model over a rational integer open of a number ring, the
logarithmic arithmetic mass has leading coefficient one. -/
theorem localized_monic_model_mass_one
    (K : Type) [Field K] [NumberField K] (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : RingOfIntegers K)))) (hQ : Q.Monic)
    (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away (s : RingOfIntegers K)) F],
      (z : F) ≠ 0 → let Q' := Q.map (MvPolynomial.map (algebraMap (Localization.Away (s : RingOfIntegers K)) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin d) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^d - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    let L := Localization.Away (s : RingOfIntegers K)
    let A := AdjoinRoot Q
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  let O := RingOfIntegers K
  let L := Localization.Away (s : O)
  let A := AdjoinRoot Q
  letI : Algebra O A := localized_monic_coefficient_algebra O (s : O) Q
  letI : Algebra L A := localized_monic_open_algebra O (s : O) Q
  letI : IsScalarTower O L A := localized_monic_coefficient_tower O (s : O) Q
  letI : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (R := ℤ) (S := O) (A := L) inferInstance inferInstance
  let V := MvPolynomial (Fin d) L
  letI : Module.Finite V A := hQ.finite_adjoinRoot
  have ftV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (R := ℤ) (S := L) (A := V) inferInstance inferInstance
  have ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (R := ℤ) (S := V) (A := A) ftV inferInstance
  have rebase (β γ : Algebra ℤ A) (h : @Algebra.FiniteType ℤ A _ _ β) : @Algebra.FiniteType ℤ A _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra _) := rebase _ _ ftA
  apply actual_model_mass_of_residue_estimate K A d Q.natDegree (s*z) (mul_ne_zero hs hz) C hC
  · intro F _ _ _
    exact monic_localized_model_points_le O F (s : O) d Q hQ
  · intro F _ _ _ hn
    have hsz : (s : F) * (z : F) ≠ 0 := by simpa only [Int.cast_mul] using hn
    have hu : IsUnit (algebraMap O F (s : O)) := by
      rw [map_intCast]; exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hsz)
    let j : L →+* F := IsLocalization.Away.lift (s : O) hu
    letI : Algebra L F := j.toAlgebra
    letI : IsScalarTower O L F := IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq (s : O) hu x).symm
    rw [Nat.card_congr (localized_coefficient_hom_equiv O L A F (s : O))]
    rw [adjoinRoot_specialization_points L F Q]
    exact good F (right_ne_zero_of_mul hsz)

end ProfiniteDomain.ArithmeticGlobalMass

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField Filter Topology PointBounds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Mass one persists on every nonempty integer open of the arithmetic model, using the same bounds on the remaining coefficient fibers. -/
theorem actual_model_integer_open_mass_of_residue_estimate
    (K A : Type) [Field K] [NumberField K] [CommRing A] [Algebra (RingOfIntegers K) A]
    [Algebra.FiniteType ℤ A] (d M : ℕ) (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (upper : ∀ (F : Type) [Field F] [Finite F] [Algebra (RingOfIntegers K) F],
      Nat.card (A →ₐ[RingOfIntegers K] F) ≤ M * Nat.card F ^ d)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (RingOfIntegers K) F], (z : F) ≠ 0 →
      |(Nat.card (A →ₐ[RingOfIntegers K] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤
        C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    ∀ w : ℤ, w ≠ 0 →
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away (w : A)),
      pointWeight (Localization.Away (w : A)) d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  intro w hw
  let O := RingOfIntegers K
  let T := Localization.Away (w : A)
  have ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (R := ℤ) (S := A) (A := T) inferInstance inferInstance
  have rebase (β γ : Algebra ℤ T) (h : @Algebra.FiniteType ℤ T _ _ β) : @Algebra.FiniteType ℤ T _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra _) := rebase _ _ ftT
  have eq (F : Type) [Field F] [Algebra O F] (hne : (w : F) ≠ 0) :
      Nat.card (T →ₐ[O] F) = Nat.card (A →ₐ[O] F) := by
    let e := principalOpenPoints (k := O) (K := F) (w : A)
    let h (f : A →ₐ[O] F) : f (w : A) ≠ 0 := by simpa only [map_intCast] using hne
    exact Nat.card_congr (e.trans (Equiv.subtypeUnivEquiv h))
  apply actual_model_mass_of_residue_estimate K T d M (w*z) (mul_ne_zero hw hz) C hC
  · intro F _ _ _
    by_cases h : (w : F) = 0
    · let e := principalOpenPoints (k := O) (K := F) (w : A)
      haveI : IsEmpty (T →ₐ[O] F) := ⟨fun x => (e x).2 (by rw [map_intCast, h])⟩
      simp
    · rw [eq F h]
      exact upper F
  · intro F _ _ _ hn
    have h : (w : F) * (z : F) ≠ 0 := by simpa only [Int.cast_mul] using hn
    rw [eq F (left_ne_zero_of_mul h)]
    exact good F (right_ne_zero_of_mul h)

set_option maxHeartbeats 2000000 in
/-- For a monic model over a rational integer open of a number ring, the
logarithmic arithmetic mass has leading coefficient one. -/
theorem localized_monic_model_all_open_mass_one
    (K : Type) [Field K] [NumberField K] (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : RingOfIntegers K)))) (hQ : Q.Monic)
    (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away (s : RingOfIntegers K)) F],
      (z : F) ≠ 0 → let Q' := Q.map (MvPolynomial.map (algebraMap (Localization.Away (s : RingOfIntegers K)) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin d) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^d - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    let L := Localization.Away (s : RingOfIntegers K)
    let A := AdjoinRoot Q
    ∀ w : ℤ, w ≠ 0 →
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away (w : A)),
      pointWeight (Localization.Away (w : A)) d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  let O := RingOfIntegers K
  let L := Localization.Away (s : O)
  let A := AdjoinRoot Q
  letI : Algebra O A := localized_monic_coefficient_algebra O (s : O) Q
  letI : Algebra L A := localized_monic_open_algebra O (s : O) Q
  letI : IsScalarTower O L A := localized_monic_coefficient_tower O (s : O) Q
  letI : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (R := ℤ) (S := O) (A := L) inferInstance inferInstance
  let V := MvPolynomial (Fin d) L
  letI : Module.Finite V A := hQ.finite_adjoinRoot
  have ftV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (R := ℤ) (S := L) (A := V) inferInstance inferInstance
  have ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (R := ℤ) (S := V) (A := A) ftV inferInstance
  have rebase (β γ : Algebra ℤ A) (h : @Algebra.FiniteType ℤ A _ _ β) : @Algebra.FiniteType ℤ A _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra _) := rebase _ _ ftA
  apply actual_model_integer_open_mass_of_residue_estimate K A d Q.natDegree (s*z) (mul_ne_zero hs hz) C hC
  · intro F _ _ _
    exact monic_localized_model_points_le O F (s : O) d Q hQ
  · intro F _ _ _ hn
    have hsz : (s : F) * (z : F) ≠ 0 := by simpa only [Int.cast_mul] using hn
    have hu : IsUnit (algebraMap O F (s : O)) := by
      rw [map_intCast]; exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hsz)
    let j : L →+* F := IsLocalization.Away.lift (s : O) hu
    letI : Algebra L F := j.toAlgebra
    letI : IsScalarTower O L F := IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq (s : O) hu x).symm
    rw [Nat.card_congr (localized_coefficient_hom_equiv O L A F (s : O))]
    rw [adjoinRoot_specialization_points L F Q]
    exact good F (right_ne_zero_of_mul hsz)


end ProfiniteDomain.ArithmeticGlobalMass

namespace ProfiniteDomain.RealPointMass

/-- With one arithmetic base dimension, the model weight is the intrinsic
closed-point weight in the successor dimension. -/
theorem normalizedMass_succ_eq_model_mass (T : Type) [CommRing T] (d : ℕ) :
    normalizedMass T (d+1) = (fun t : ℝ =>
      (∑' m : MaximalSpectrum T, ArithmeticGlobalMass.pointWeight T d t m) / Real.log (1/t)) := by
  funext t
  simp only [normalizedMass, ArithmeticGlobalMass.pointWeight, Nat.cast_add, Nat.cast_one]

end ProfiniteDomain.RealPointMass

namespace ProfiniteDomain.Spreading

/-- Closing a principal subscheme commutes with passing to an integer open. -/
noncomputable def principal_boundary_integer_open (A : Type*) [CommRing A] (a : A) (z : ℤ) :
    (Localization.Away (z : A) ⧸
      Ideal.span {algebraMap A (Localization.Away (z : A)) a}) ≃+*
      Localization.Away (z : A ⧸ Ideal.span {a}) := by
  let I : Ideal A := Ideal.span {a}
  let T := Localization.Away (z : A)
  let J : Ideal T := I.map (algebraMap A T)
  have hJ : J = Ideal.span {algebraMap A T a} := by simp [J, I, Ideal.map_span]
  let q := Ideal.quotientMap J (algebraMap A T) (Ideal.le_comap_map : I ≤ J.comap _)
  letI : Algebra (A ⧸ I) (T ⧸ J) := q.toAlgebra
  letI : IsLocalization.Away (Ideal.Quotient.mk I (z : A)) (T ⧸ J) := by
    simp only [IsLocalization.Away, ← Submonoid.map_powers]
    apply IsLocalization.of_surjective (Submonoid.powers (z : A)) T (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    · exact (Ideal.quotientMap_comp_mk _).symm
    · simp only [Ideal.mk_ker, J, le_refl]
  letI : IsLocalization.Away (z : A ⧸ I) (T ⧸ J) := by
    simpa only [map_intCast] using (inferInstance : IsLocalization.Away (Ideal.Quotient.mk I (z : A)) (T ⧸ J))
  exact (Ideal.quotEquivOfEq hJ.symm).trans
    (IsLocalization.algEquiv (Submonoid.powers (z : A ⧸ I)) (T ⧸ J) _).toRingEquiv

/-- An ordinary principal open followed by an integer open may be taken in the
opposite order. Both localize the original ring at the same element. -/
noncomputable def principal_open_integer_open (A : Type*) [CommRing A] (a : A) (z : ℤ) :
    Localization.Away (algebraMap A (Localization.Away (z : A)) a) ≃+*
      Localization.Away (z : Localization.Away a) := by
  let T := Localization.Away a
  let V := Localization.Away (z : T)
  let Z := Localization.Away (z : A)
  let U := Localization.Away (algebraMap A Z a)
  letI : IsLocalization.Away (algebraMap A T (z : A)) V := by rw [map_intCast]; infer_instance
  letI : IsLocalization.Away (a * (z : A)) V := IsLocalization.Away.mul' T V a (z : A)
  letI : IsLocalization.Away (a * (z : A)) U := IsLocalization.Away.mul Z U (z : A) a
  exact (IsLocalization.algEquiv (Submonoid.powers (a * (z : A))) U V).toRingEquiv

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.TwoComponentMass

open FiniteProductMass RealPointMass Filter Topology

/-- A ring isomorphism transports convergence of the exact closed-point series. -/
theorem summable_weight_of_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (d : ℕ) (t : ℝ) (h : Summable (pointWeight B d t)) : Summable (pointWeight A d t) := by
  apply (h.comp_injective (closedEquiv e).injective).congr
  intro m
  unfold pointWeight
  rw [Nat.card_congr (Ideal.quotientEquiv m.asIdeal (closedEquiv e m).asIdeal e rfl).toEquiv]
  rfl

/-- Two birational arithmetic models of the same dimension have matching leading
mass on a common integer open once their principal boundaries become negligible. -/
theorem exists_integer_open_mass_of_common_chart
    (boundary : ∀ (T : Type) [CommRing T] [Algebra.FiniteType ℤ T] (D : ℕ),
      ringKrullDim T + 1 ≤ (D : WithBot ℕ∞) → ∃ n : ℤ, n ≠ 0 ∧ ∀ m : ℤ, n ∣ m →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Localization.Away (m : T)) D t)) ∧
        Tendsto (normalizedMass (Localization.Away (m : T)) D) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (transfer : ∀ {X Y : Type} [CommRing X] [CommRing Y] [Algebra.FiniteType ℤ X] [Algebra.FiniteType ℤ Y]
      (a : X) (b : Y), (Localization.Away a ≃+* Localization.Away b) → ∀ d : ℕ,
      Tendsto (normalizedMass X d) (𝓝[>] (0 : ℝ)) (𝓝 1) →
      Tendsto (normalizedMass (X ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Y ⧸ Ideal.span {b}) d t)) →
      Tendsto (normalizedMass (Y ⧸ Ideal.span {b}) d) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      Tendsto (normalizedMass Y d) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] (D : ℕ)
    (hdA : ringKrullDim A = D) (hdB : ringKrullDim B = D)
    (a : A) (ha : a ≠ 0) (b : B) (hb : b ≠ 0) (e : Localization.Away a ≃+* Localization.Away b)
    (massA : ∀ w : ℤ, w ≠ 0 →
      Tendsto (normalizedMass (Localization.Away (w : A)) D) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : B)) D) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let U := A ⧸ Ideal.span {a}
  let V := B ⧸ Ideal.span {b}
  have hft (X : Type) [CommRing X] (I : Ideal X) [Algebra.FiniteType ℤ X] :
      @Algebra.FiniteType ℤ (X ⧸ I) _ _ (Ring.toIntAlgebra _) := by
    exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mk I).toIntAlgHom Ideal.Quotient.mk_surjective
  letI : Algebra.FiniteType ℤ U := hft A _
  letI : Algebra.FiniteType ℤ V := hft B _
  have hU : ringKrullDim U + 1 ≤ (D : WithBot ℕ∞) :=
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero ha)).trans hdA.le
  have hV : ringKrullDim V + 1 ≤ (D : WithBot ℕ∞) :=
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hb)).trans hdB.le
  obtain ⟨r,hr,hu⟩ := boundary U D hU
  obtain ⟨s,hs,hv⟩ := boundary V D hV
  let w := r*s
  have hw : w ≠ 0 := mul_ne_zero hr hs
  let X := Localization.Away (w : A)
  let Y := Localization.Away (w : B)
  have rebase (T : Type) [CommRing T] (α β : Algebra ℤ T) (h : @Algebra.FiniteType ℤ T _ _ α) :
      @Algebra.FiniteType ℤ T _ _ β := by
    cases Subsingleton.elim α β
    exact h
  have ftX : Algebra.FiniteType ℤ X := Algebra.FiniteType.trans (R := ℤ) (S := A) (A := X) inferInstance inferInstance
  have ftY : Algebra.FiniteType ℤ Y := Algebra.FiniteType.trans (R := ℤ) (S := B) (A := Y) inferInstance inferInstance
  let a' := algebraMap A X a
  let b' := algebraMap B Y b
  let ex := Spreading.principal_boundary_integer_open A a w
  let ey := Spreading.principal_boundary_integer_open B b w
  let eopen := ((Spreading.principal_open_integer_open A a w).trans (Spreading.integerOpenCongr e w)).trans
    (Spreading.principal_open_integer_open B b w).symm
  obtain ⟨_,huz⟩ := hu w (dvd_mul_right r s)
  obtain ⟨hvs,hvz⟩ := hv w (dvd_mul_left s r)
  refine ⟨w,hw,@transfer X Y _ _ (rebase X _ _ ftX) (rebase Y _ _ ftY) a' b' eopen D (massA w hw) ?_ ?_ ?_⟩
  · rw [normalizedMass_congr ex D]
    exact huz
  · filter_upwards [hvs] with t ht
    exact summable_weight_of_equiv ey D t ht
  · rw [normalizedMass_congr ey D]
    exact hvz

end ProfiniteDomain.TwoComponentMass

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


namespace ProfiniteDomain.FiniteConstants

open scoped TensorProduct nonZeroDivisors

/-- Over the full field of algebraic constants of a perfect field, a function
field is geometrically irreducible and geometrically reduced. -/
theorem geometrically_integral_over_full_constants (F K : Type) [Field F] [PerfectField F]
    [Field K] [Algebra F K] :
    Algebra.IsGeometricallyIrreducible (algebraicClosure F K) K ∧
      Algebra.IsGeometricallyReduced (algebraicClosure F K) K := by
  let E := algebraicClosure F K
  let Ω := AlgebraicClosure E
  letI : IsDomain (K ⊗[E] Ω) := isDomain_tensor_algebraicClosure_over_constants F K
  have hi : IrreducibleSpace (PrimeSpectrum (K ⊗[E] Ω)) := inferInstance
  have hg : Algebra.IsGeometricallyIrreducible E K :=
    ((AlgebraicGeometry.geometricallyIrreducible_tfae E K (SeparableClosure E) Ω).out 3 4).mp hi
  letI : IsDomain (Ω ⊗[E] K) :=
    (Algebra.TensorProduct.comm E Ω K).toMulEquiv.isDomain (K ⊗[E] Ω)
  exact ⟨hg, (Algebra.isGeometricallyReduced_field_iff E K).mpr inferInstance⟩

/-- For an arithmetic source of positive relative dimension, the actual full
algebraic constant field supplies all four field-theoretic inputs to generic-line
Bertini. The source ring need not contain its constants. -/
theorem arithmetic_constant_field_bertini_inputs (A K : Type) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    (hn : ¬ NumberField K) :
    let k := algebraicClosure ℚ K
    NumberField k ∧ Algebra.EssFiniteType k K ∧ Algebra.IsGeometricallyIrreducible k K ∧
      Algebra.IsGeometricallyReduced k K ∧ ∃ z : K, Transcendental k z := by
  let k := algebraicClosure ℚ K
  letI : NumberField k := numberField_constants_of_finiteType_int A K
  letI : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType ℤ K := Algebra.EssFiniteType.comp ℤ A K
  letI : Algebra.EssFiniteType ℚ K := Algebra.EssFiniteType.of_comp ℤ ℚ K
  letI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.of_comp ℚ k K
  obtain ⟨hir, hred⟩ := geometrically_integral_over_full_constants ℚ K
  refine ⟨inferInstance, inferInstance, hir, hred, ?_⟩
  by_contra h
  letI : Algebra.IsAlgebraic k K :=
    ⟨fun x => Classical.byContradiction fun hx => h ⟨x, hx⟩⟩
  letI : Module.Finite k K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact hn (NumberField.of_module_finite k K)

end ProfiniteDomain.FiniteConstants

namespace ProfiniteDomain.PointBounds

open Polynomial ProfiniteDomain.GenericLine

/-- The actual fraction field of a finite-type integer domain which is not a
number field has a primitive monic coordinate presentation and an absolutely
irreducible generic plane section over its own algebraic number field of constants. -/
theorem exists_arithmetic_primitive_model_with_generic_plane (A K : Type)
    [CommRing A] [IsDomain A] [Algebra.FiniteType ℤ A] [Field K] [CharZero K]
    [Algebra A K] [IsFractionRing A K] (hn : ¬ NumberField K) :
    let k := algebraicClosure ℚ K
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
          (algebraMap E (AlgebraicClosure E))) := by
  let k := algebraicClosure ℚ K
  obtain ⟨hnum, hft, hgi, _, z, hz⟩ := FiniteConstants.arithmetic_constant_field_bertini_inputs A K hn
  letI : NumberField k := hnum
  letI : Algebra.EssFiniteType k K := hft
  letI : Algebra.IsGeometricallyIrreducible k K := hgi
  exact exists_primitive_model_with_generic_plane k K hz

end ProfiniteDomain.PointBounds


namespace ProfiniteDomain.Components

open ProfiniteDomain.Decomposition

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On an affine characteristic-zero arithmetic domain of dimension at most one,
every closed point has height exactly one. -/
theorem closed_height_one_of_charZero_dimension_one (C : Type) [CommRing C] [IsDomain C]
    [CharZero C] [Algebra.FiniteType ℤ C] [Ring.KrullDimLE 1 C]
    (P : Ideal C) (hP : P.IsMaximal) : P.height = 1 := by
  have hn : P ≠ ⊥ := by
    rintro rfl
    letI : Finite (C ⧸ (⊥ : Ideal C)) := Arithmetic.finite_closed_residue C ⟨_, hP⟩
    letI : Finite C := Finite.of_equiv _ (RingEquiv.quotientBot C).toEquiv
    exact not_finite C
  apply le_antisymm
  · have h : (P.height : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) :=
      (Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top).trans
        (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 C))
    exact_mod_cast h
  · exact Order.one_le_iff_ne_zero.mpr (fun h => hn (Ideal.height_eq_zero_iff_eq_bot.mp h))

/-- The global dimension is the common dimension of closed stalks. -/
theorem ringKrullDim_eq_of_uniform_closed_stalks (A : Type) [CommRing A] [Nontrivial A]
    (d : WithBot ℕ∞) (h : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = d) :
    ringKrullDim A = d := by
  have hheight (M : Ideal A) (hM : M.IsMaximal) : (M.height : WithBot ℕ∞) = d := by
    let m : MaximalSpectrum A := ⟨M, hM⟩
    letI : M.IsPrime := hM.isPrime
    exact (IsLocalization.AtPrime.ringKrullDim_eq_height M (Stalk m)).symm.trans (h m)
  refine le_antisymm ((ringKrullDim_le_iff_isMaximal_height_le _).mpr fun M hm => (hheight M hm).le) ?_
  obtain ⟨M,hM⟩ := Ideal.exists_maximal (α := A)
  exact (hheight M hM).symm.le.trans (Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top)

/-- Every nonempty principal open of an affine arithmetic domain with uniform
closed stalk dimension retains that dimension, at every closed point and globally. -/
theorem principal_open_dimension_of_uniform_closed_stalks (A : Type) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] (d : WithBot ℕ∞)
    (h : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = d) (x : A) (hx : x ≠ 0) :
    (∀ m : MaximalSpectrum (Localization.Away x), ringKrullDim (Stalk m) = d) ∧
      ringKrullDim (Localization.Away x) = d := by
  let B := Localization.Away x
  letI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  have hb (m : MaximalSpectrum B) : ringKrullDim (Stalk m) = d :=
    (localizedClosedDimension A x m).trans (h (closedPointsLocalizedEquiv A x m).1)
  exact ⟨hb, ringKrullDim_eq_of_uniform_closed_stalks B d hb⟩

/-- A monic equation over affine d-space over an arithmetic curve has closed
stalk dimension d+1. Monicity makes the algebra both finite and flat over that
polynomial ring, so prime height agrees with contracted prime height. -/
theorem monic_arithmetic_curve_closed_stalk_dimension
    (C : Type) [CommRing C] [IsDomain C] [CharZero C]
    [Algebra.FiniteType ℤ C] [Ring.KrullDimLE 1 C] (d : ℕ)
    (P : Polynomial (MvPolynomial (Fin d) C)) (hP : P.Monic)
    (m : MaximalSpectrum (AdjoinRoot P)) :
    ringKrullDim (Stalk m) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
  let D := MvPolynomial (Fin d) C
  let Q := AdjoinRoot P
  letI : Module.Finite D Q := hP.finite_adjoinRoot
  letI : Module.Free D Q := hP.free_adjoinRoot
  letI : Algebra.HasGoingDown D Q := Algebra.HasGoingDown.of_flat
  letI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℤ C
  letI : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  letI : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := ℤ) (B := C)
  have hu := height_under_integral_goingDown (A := D) m.asIdeal
  have hd := height_maximal_mvPolynomial_of_base C 1 (closed_height_one_of_charZero_dimension_one C) d
    (m.asIdeal.under D) (Ideal.IsMaximal.under D m.asIdeal)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m.asIdeal (Stalk m), hu, hd]
  norm_cast <;> simp [add_comm]

private theorem finiteType_change_integer_algebra {A : Type} [CommRing A] {a b : Algebra ℤ A}
    (h : @Algebra.FiniteType ℤ A _ _ a) : @Algebra.FiniteType ℤ A _ _ b :=
  (Subsingleton.elim a b) ▸ h

/-- A monic domain model over O_K[1/s] has dimension d+1 globally, at every
closed stalk, and globally and at every closed stalk of every nonempty principal open. -/
theorem number_ring_monic_quotient_dimensions (K : Type) [Field K] [NumberField K]
    (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (P : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : NumberField.RingOfIntegers K))))
    (hP : P.Monic)
    [IsDomain (AdjoinRoot P)] :
    let Q := AdjoinRoot P
    let D : WithBot ℕ∞ := (d+1 : ℕ)
    (∀ m : MaximalSpectrum Q, ringKrullDim (Stalk m) = D) ∧ ringKrullDim Q = D ∧
      ∀ x : Q, x ≠ 0 → (∀ m : MaximalSpectrum (Localization.Away x), ringKrullDim (Stalk m) = D) ∧
        ringKrullDim (Localization.Away x) = D := by
  let O := NumberField.RingOfIntegers K
  let C := Localization.Away (s : O)
  let B := MvPolynomial (Fin d) C
  let Q := AdjoinRoot P
  let D : WithBot ℕ∞ := (d+1 : ℕ)
  have hr := powers_le_nonZeroDivisors_of_noZeroDivisors (Int.cast_ne_zero.mpr hs : (s : O) ≠ 0)
  letI : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hr
  letI : IsDedekindDomain C := IsLocalization.isDedekindDomain O hr C
  letI : CharZero C := charZero_of_injective_ringHom (IsLocalization.injective C hr)
  have hftC : Algebra.FiniteType ℤ C := Algebra.FiniteType.trans (S := O) inferInstance inferInstance
  have hftB : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := C) hftC inferInstance
  letI : Module.Finite B Q := hP.finite_adjoinRoot
  have hftQ : Algebra.FiniteType ℤ Q := Algebra.FiniteType.trans (S := B) hftB inferInstance
  have hcl (m : MaximalSpectrum Q) : ringKrullDim (Stalk m) = D :=
    @monic_arithmetic_curve_closed_stalk_dimension C _ _ _ (finiteType_change_integer_algebra hftC)
      _ d P hP m
  exact ⟨hcl, ringKrullDim_eq_of_uniform_closed_stalks Q D hcl, fun x hx =>
    @principal_open_dimension_of_uniform_closed_stalks Q _ _ (finiteType_change_integer_algebra hftQ)
      D hcl x hx⟩

/-- An isomorphism of nonempty principal opens identifies global dimensions
when the two ambient domains have uniform closed stalk dimension. -/
theorem dimension_eq_of_common_principal_open {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B]
    (a : A) (ha : a ≠ 0) (b : B) (hb : b ≠ 0) (e : Localization.Away a ≃+* Localization.Away b)
    (hdA : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ringKrullDim A)
    (d : WithBot ℕ∞) (hdB : ∀ m : MaximalSpectrum B, ringKrullDim (Stalk m) = d) :
    ringKrullDim A = d :=
  (principal_open_dimension_of_uniform_closed_stalks A _ hdA a ha).2.symm.trans
    ((ringKrullDim_eq_of_ringEquiv e).trans
      (principal_open_dimension_of_uniform_closed_stalks B d hdB b hb).2)

end ProfiniteDomain.Components
