import OMAStatements.S_mo_361229
import W29ArithmeticModels

namespace ProfiniteDomain.PointBounds

open scoped TensorProduct

/-- Uniform geometric point count on every positive-dimensional geometrically
integral affine algebra over a finite field. -/
theorem geometric_affine_point_threshold
    (k B : Type) [Field k] [Finite k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsDomain (B ⊗[k] AlgebraicClosure k)] (n : ℕ)
    (hd : ringKrullDim B = (n : WithBot ℕ∞) + 1) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (B →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^(n+1) - 1| ≤ ε := by
  apply geometric_point_threshold_of_generic_models k B n hd
  intro K _ _ _ _ A _ _ z hz
  letI : Algebra.IsGeometricallyIrreducible k K :=
    ((AlgebraicGeometry.geometricallyIrreducible_tfae k K
      (separableClosure k (AlgebraicClosure k)) (AlgebraicClosure k)).out 3 4).mp
        (inferInstance : IrreducibleSpace (PrimeSpectrum (K ⊗[k] AlgebraicClosure k)))
  exact exists_affine_point_threshold_of_transcendental k K A hz

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PrimeEndgame

open OMA.S_mo_361229

/-- The prime-characteristic case of the registered profinite domain-transfer question. -/
theorem prime_characteristic_domain_transfer
    (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (domain : IsDomain R) : IsDomain S := by
  letI := domain
  apply domain_of_prime_periodic_estimate p R S e
  intro A _ _ _ _ d hd
  obtain ⟨r, hr, hp⟩ := PointBounds.integral_periodic_threshold_of_geometric (ZMod p) A d hd
    (fun E B _ _ _ _ _ _ n => PointBounds.geometric_affine_point_threshold E B n)
  obtain ⟨M, hM⟩ := hp (1/4) (by norm_num)
  refine ⟨r, hr, M, fun F _ _ _ hF => ?_⟩
  have h := hM F hF
  split_ifs at h <;> simpa [FrobeniusCounts.orbitContribution, *] using h

end ProfiniteDomain.PrimeEndgame

/- The conditional composition below was kernel-checked in run 47495980399. Its five
local geometry/mass abbreviations and its mass-normalization identity are supplied by
the compiled project import above. The proof terms keep their original argument order. -/
namespace ProfiniteDomain
namespace EndpointTest
open NumberField Polynomial RealPointMass Decomposition GenericLine Filter Topology OMA.S_mo_361229
open scoped TensorProduct
section

variable (h_exists_numberRing_integer_open : ∀ (A K : Type) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] [Field K] [NumberField K] [Algebra A K] [IsFractionRing A K], ∃ n : ℤ, n ≠ 0 ∧ Nonempty (Localization.Away (n : A) ≃+*
      Localization.Away (n : NumberField.RingOfIntegers K)))

variable (h_principal_open_dimension_of_uniform_closed_stalks : ∀ (A : Type) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] (d : WithBot ℕ∞)
    (h : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = d) (x : A) (hx : x ≠ 0), (∀ m : MaximalSpectrum (Localization.Away x), ringKrullDim (Stalk m) = d) ∧
      ringKrullDim (Localization.Away x) = d)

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

variable (h_exists_integral_bertini_model_of_primitive_data : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] {n : ℕ}
    (t : Fin (n+1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n+1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (E : Type) [Field E] [Algebra k E] (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun i : Fin n × Fin 3 => p i.1 i.2))
    (hpar : IntermediateField.adjoin k (Set.range fun i : Fin n × Fin 3 => p i.1 i.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E)))), ∃ (s : ℤ), s ≠ 0 ∧
      ∃ Q : Polynomial (MvPolynomial (Fin (n+1)) (Localization.Away (s : RingOfIntegers k))),
      let O := Localization.Away (s : RingOfIntegers k)
      let A := AdjoinRoot Q
      Q.Monic ∧ IsDomain A ∧ (∃ α : Algebra A K, @IsFractionRing A _ K _ α) ∧
      ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (F : Type) [Field F] [Fintype F] [Algebra O F], (z : F) ≠ 0 →
        let Q' := Q.map (MvPolynomial.map (algebraMap O F))
        |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
          (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)))

variable (h_common_principal_open_of_same_fraction_field : ∀ (k A B K : Type) [CommRing k] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field K] [Algebra k A] [Algebra k B] [Algebra k K]
    [Algebra A K] [Algebra B K] [IsScalarTower k A K] [IsScalarTower k B K]
    [IsFractionRing A K] [IsFractionRing B K] [Algebra.FiniteType k A] [Algebra.FiniteType k B], ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧
      Nonempty (Localization.Away a ≃ₐ[k] Localization.Away b))

variable (h_localized_monic_model_all_open_mass_one : ∀ (K : Type) [Field K] [NumberField K] (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : RingOfIntegers K)))) (hQ : Q.Monic)
    (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away (s : RingOfIntegers K)) F],
      (z : F) ≠ 0 → let Q' := Q.map (MvPolynomial.map (algebraMap (Localization.Away (s : RingOfIntegers K)) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin d) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^d - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))), let L := Localization.Away (s : RingOfIntegers K)
    let A := AdjoinRoot Q
    ∀ w : ℤ, w ≠ 0 →
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away (w : A)),
      ArithmeticGlobalMass.pointWeight (Localization.Away (w : A)) d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1))

variable (h_exists_integer_open_mass_of_common_chart : ∀ (boundary : ∀ (T : Type) [CommRing T] [Algebra.FiniteType ℤ T] (D : ℕ),
      ringKrullDim T + 1 ≤ (D : WithBot ℕ∞) → ∃ n : ℤ, n ≠ 0 ∧ ∀ m : ℤ, n ∣ m →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (TwoComponentMass.pointWeight (Localization.Away (m : T)) D t)) ∧
        Tendsto (normalizedMass (Localization.Away (m : T)) D) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (transfer : ∀ {X Y : Type} [CommRing X] [CommRing Y] [Algebra.FiniteType ℤ X] [Algebra.FiniteType ℤ Y]
      (a : X) (b : Y), (Localization.Away a ≃+* Localization.Away b) → ∀ d : ℕ,
      Tendsto (normalizedMass X d) (𝓝[>] (0 : ℝ)) (𝓝 1) →
      Tendsto (normalizedMass (X ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (TwoComponentMass.pointWeight (Y ⧸ Ideal.span {b}) d t)) →
      Tendsto (normalizedMass (Y ⧸ Ideal.span {b}) d) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      Tendsto (normalizedMass Y d) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] (D : ℕ)
    (hdA : ringKrullDim A = D) (hdB : ringKrullDim B = D)
    (a : A) (ha : a ≠ 0) (b : B) (hb : b ≠ 0) (e : Localization.Away a ≃+* Localization.Away b)
    (massA : ∀ w : ℤ, w ≠ 0 →
      Tendsto (normalizedMass (Localization.Away (w : A)) D) (𝓝[>] (0 : ℝ)) (𝓝 1)), ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : B)) D) (𝓝[>] (0 : ℝ)) (𝓝 1))

variable (h_exists_negligible_integer_open_of_dimension_gap : ∀ (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] (D : ℕ) (gap : ringKrullDim A + 1 ≤ (D : WithBot ℕ∞)), ∃ n : ℤ, n ≠ 0 ∧ ∀ m : ℤ, n ∣ m →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (TwoComponentMass.pointWeight (Localization.Away (m : A)) D t)) ∧
      Tendsto (normalizedMass (Localization.Away (m : A)) D) (𝓝[>] (0 : ℝ)) (𝓝 0))

variable (h_mass_one_of_equiv_principal_opens : ∀ {A B : Type} [CommRing A] [CommRing B]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] (a : A) (b : B)
    (e : Localization.Away a ≃+* Localization.Away b) (d : ℕ)
    (hA : Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hzA : Tendsto (normalizedMass (A ⧸ Ideal.span {a}) d) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hsB : ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (TwoComponentMass.pointWeight (B ⧸ Ideal.span {b}) d t))
    (hzB : Tendsto (normalizedMass (B ⧸ Ideal.span {b}) d) (𝓝[>] (0 : ℝ)) (𝓝 0)), Tendsto (normalizedMass B d) (𝓝[>] (0 : ℝ)) (𝓝 1))

variable (h_charZero_domain_transfer_of_positive_uniform_mass : ∀ (massOpen : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
      (k : ℕ), ringKrullDim A = ((k + 1) + 1 : ℕ) →
        (∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ((k + 1) + 1 : ℕ)) →
        ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : A)) ((k+1)+1))
          (𝓝[>] (0 : ℝ)) (𝓝 1))
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S), IsDomain S)

variable (h_prime_characteristic_domain_transfer : ∀ (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (domain : IsDomain R), IsDomain S)

include h_common_principal_open_of_same_fraction_field in
/-- Integral models of a common fraction field have isomorphic principal opens. -/
private theorem common_integer_principal_open_of_same_fraction_field
    (A B K : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field K]
    [Algebra A K] [Algebra B K] [IsFractionRing A K] [IsFractionRing B K]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (Localization.Away a ≃+* Localization.Away b) := by
  obtain ⟨a,b,ha,hb,⟨e⟩⟩ := h_common_principal_open_of_same_fraction_field ℤ A B K
  exact ⟨a,b,ha,hb,⟨e.toRingEquiv⟩⟩

include h_exists_numberRing_integer_open h_principal_open_dimension_of_uniform_closed_stalks in
private theorem not_number_field_of_uniform_dimension (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] (d : ℕ)
    (hu : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ((d+1)+1 : ℕ)) :
    ¬ NumberField (FractionRing A) := by
  intro hf
  letI : NumberField (FractionRing A) := hf
  let O := RingOfIntegers (FractionRing A)
  obtain ⟨z,hz,⟨e⟩⟩ := h_exists_numberRing_integer_open A (FractionRing A)
  let T := Localization.Away (z : O)
  have hzO : (z : O) ≠ 0 := Int.cast_ne_zero.mpr hz
  let hreg := powers_le_nonZeroDivisors_of_noZeroDivisors hzO
  letI : IsDomain T := IsLocalization.Away.isDomain _ hzO
  letI : IsDedekindDomain T := IsLocalization.isDedekindDomain O hreg T
  have hlo := (h_principal_open_dimension_of_uniform_closed_stalks A (((d+1)+1 : ℕ) : WithBot ℕ∞)
    hu (z : A) (Int.cast_ne_zero.mpr hz)).2
  have hle : ringKrullDim T ≤ 1 := Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 T)
  rw [← ringKrullDim_eq_of_ringEquiv e, hlo] at hle
  have hnat : d+1+1 ≤ 1 := by exact_mod_cast hle
  omega


set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
include h_exists_numberRing_integer_open h_principal_open_dimension_of_uniform_closed_stalks h_number_ring_monic_quotient_dimensions h_dimension_eq_of_common_principal_open h_numberField_constants_of_finiteType_int h_exists_arithmetic_primitive_model_with_generic_plane h_exists_integral_bertini_model_of_primitive_data h_common_principal_open_of_same_fraction_field h_localized_monic_model_all_open_mass_one h_exists_integer_open_mass_of_common_chart h_exists_negligible_integer_open_of_dimension_gap h_mass_one_of_equiv_principal_opens in
private theorem uniform_arithmetic_domain_mass (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] (d : ℕ)
    (hd : ringKrullDim A = ((d+1)+1 : ℕ))
    (hu : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ((d+1)+1 : ℕ)) :
    ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : A)) ((d+1)+1))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let K := FractionRing A
  let k := algebraicClosure ℚ K
  have hn := not_number_field_of_uniform_dimension h_exists_numberRing_integer_open h_principal_open_dimension_of_uniform_closed_stalks A d hu
  letI : NumberField k := h_numberField_constants_of_finiteType_int A K
  obtain ⟨n,t,y,P,_,hP,hker,_,hgen,E,_,_,p,hind,hpar,habs⟩ :=
    h_exists_arithmetic_primitive_model_with_generic_plane A K hn
  obtain ⟨s,hs,Q,hQ,hdom,⟨α,hfrac⟩,z,hz,C,hC,hbound⟩ :=
    h_exists_integral_bertini_model_of_primitive_data k K t y P hP hker hgen E p hind hpar habs
  let L := Localization.Away (s : RingOfIntegers k)
  let V := MvPolynomial (Fin (n+1)) L
  let B := AdjoinRoot Q
  letI : IsDomain B := hdom
  letI : Algebra B K := α
  letI : IsFractionRing B K := hfrac
  letI : Module.Finite V B := hQ.finite_adjoinRoot
  have ftL : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (R := ℤ) (S := RingOfIntegers k)
    (A := L) inferInstance inferInstance
  have ftV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (R := ℤ) (S := L) (A := V) ftL inferInstance
  have ftB : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (R := ℤ) (S := V) (A := B) ftV inferInstance
  have rebase (β γ : Algebra ℤ B) (h : @Algebra.FiniteType ℤ B _ _ β) : @Algebra.FiniteType ℤ B _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra _) := rebase _ _ ftB
  obtain ⟨a,b,ha,hb,⟨e⟩⟩ := common_integer_principal_open_of_same_fraction_field h_common_principal_open_of_same_fraction_field A B K
  obtain ⟨hcl,hdB,_⟩ := h_number_ring_monic_quotient_dimensions k s hs (n+1) Q hQ
  have heq := h_dimension_eq_of_common_principal_open a ha b hb e
    (fun m => (hu m).trans hd.symm) (((n+1)+1 : ℕ) : WithBot ℕ∞) hcl
  have hnat : ((d+1)+1 : ℕ) = (n+1)+1 := by exact_mod_cast (hd.symm.trans heq)
  have mass : ∀ w : ℤ, w ≠ 0 → Tendsto (normalizedMass (Localization.Away (w : B)) ((n+1)+1))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro w hw
    have h := h_localized_monic_model_all_open_mass_one k s hs (n+1) Q hQ z hz C hC hbound w hw
    rw [RealPointMass.normalizedMass_succ_eq_model_mass]
    exact h
  rw [hnat]
  exact h_exists_integer_open_mass_of_common_chart h_exists_negligible_integer_open_of_dimension_gap
    h_mass_one_of_equiv_principal_opens ((n+1)+1) hdB heq b hb a ha e.symm mass


set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
include h_exists_numberRing_integer_open h_principal_open_dimension_of_uniform_closed_stalks h_number_ring_monic_quotient_dimensions h_dimension_eq_of_common_principal_open h_numberField_constants_of_finiteType_int h_exists_arithmetic_primitive_model_with_generic_plane h_exists_integral_bertini_model_of_primitive_data h_common_principal_open_of_same_fraction_field h_localized_monic_model_all_open_mass_one h_exists_integer_open_mass_of_common_chart h_exists_negligible_integer_open_of_dimension_gap h_mass_one_of_equiv_principal_opens h_charZero_domain_transfer_of_positive_uniform_mass h_prime_characteristic_domain_transfer in
private theorem profinite_completion_domain_transfer : ∀ (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂],
    Algebra.FiniteType ℤ R₁ → Algebra.FiniteType ℤ R₂ →
    Nonempty (profCompl R₁ ≃+* profCompl R₂) → IsDomain R₁ → IsDomain R₂ := by
  intro R S _ _ hR hS he hr
  letI : Algebra.FiniteType ℤ R := hR
  letI : Algebra.FiniteType ℤ S := hS
  letI : IsDomain R := hr
  obtain ⟨e⟩ := he
  rcases CharP.exists' R with hc | ⟨p,hp,hc⟩
  · letI : CharZero R := hc
    exact h_charZero_domain_transfer_of_positive_uniform_mass
      (uniform_arithmetic_domain_mass h_exists_numberRing_integer_open h_principal_open_dimension_of_uniform_closed_stalks h_number_ring_monic_quotient_dimensions h_dimension_eq_of_common_principal_open h_numberField_constants_of_finiteType_int h_exists_arithmetic_primitive_model_with_generic_plane h_exists_integral_bertini_model_of_primitive_data h_common_principal_open_of_same_fraction_field h_localized_monic_model_all_open_mass_one h_exists_integer_open_mass_of_common_chart h_exists_negligible_integer_open_of_dimension_gap h_mass_one_of_equiv_principal_opens) e
  · letI : Fact p.Prime := hp
    letI : CharP R p := hc
    exact h_prime_characteristic_domain_transfer p R S e hr


end
end EndpointTest
end ProfiniteDomain

namespace ProfiniteDomain.TwoComponentMass

open Filter Topology
open ProfiniteDomain Decomposition RealPointMass

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The normalized mass of a suitable integer open tends to one. -/
theorem uniform_arithmetic_domain_mass (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] (d : ℕ)
    (hd : ringKrullDim A = ((d+1)+1 : ℕ))
    (hu : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ((d+1)+1 : ℕ)) :
    ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : A)) ((d+1)+1))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  exact EndpointTest.uniform_arithmetic_domain_mass
    (h_exists_numberRing_integer_open := @Spreading.exists_numberRing_integer_open)
    (h_principal_open_dimension_of_uniform_closed_stalks := @Components.principal_open_dimension_of_uniform_closed_stalks)
    (h_number_ring_monic_quotient_dimensions := @Components.number_ring_monic_quotient_dimensions)
    (h_dimension_eq_of_common_principal_open := @Components.dimension_eq_of_common_principal_open)
    (h_numberField_constants_of_finiteType_int := @FiniteConstants.numberField_constants_of_finiteType_int)
    (h_exists_arithmetic_primitive_model_with_generic_plane := @PointBounds.exists_arithmetic_primitive_model_with_generic_plane)
    (h_exists_integral_bertini_model_of_primitive_data := @PointBounds.exists_integral_bertini_model_of_primitive_data)
    (h_common_principal_open_of_same_fraction_field := @Spreading.common_principal_open_of_same_fraction_field)
    (h_localized_monic_model_all_open_mass_one := @ArithmeticGlobalMass.localized_monic_model_all_open_mass_one)
    (h_exists_integer_open_mass_of_common_chart := @TwoComponentMass.exists_integer_open_mass_of_common_chart)
    (h_exists_negligible_integer_open_of_dimension_gap := @TwoComponentMass.exists_negligible_integer_open_of_dimension_gap)
    (h_mass_one_of_equiv_principal_opens := @TwoComponentMass.mass_one_of_equiv_principal_opens)
    A d hd hu

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain

open OMA.S_mo_361229

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Domain transfer for finitely generated commutative rings. -/
theorem profinite_completion_domain_transfer : ∀ (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂],
    Algebra.FiniteType ℤ R₁ → Algebra.FiniteType ℤ R₂ →
    Nonempty (profCompl R₁ ≃+* profCompl R₂) → IsDomain R₁ → IsDomain R₂ := by
  exact EndpointTest.profinite_completion_domain_transfer
    (h_exists_numberRing_integer_open := @Spreading.exists_numberRing_integer_open)
    (h_principal_open_dimension_of_uniform_closed_stalks := @Components.principal_open_dimension_of_uniform_closed_stalks)
    (h_number_ring_monic_quotient_dimensions := @Components.number_ring_monic_quotient_dimensions)
    (h_dimension_eq_of_common_principal_open := @Components.dimension_eq_of_common_principal_open)
    (h_numberField_constants_of_finiteType_int := @FiniteConstants.numberField_constants_of_finiteType_int)
    (h_exists_arithmetic_primitive_model_with_generic_plane := @PointBounds.exists_arithmetic_primitive_model_with_generic_plane)
    (h_exists_integral_bertini_model_of_primitive_data := @PointBounds.exists_integral_bertini_model_of_primitive_data)
    (h_common_principal_open_of_same_fraction_field := @Spreading.common_principal_open_of_same_fraction_field)
    (h_localized_monic_model_all_open_mass_one := @ArithmeticGlobalMass.localized_monic_model_all_open_mass_one)
    (h_exists_integer_open_mass_of_common_chart := @TwoComponentMass.exists_integer_open_mass_of_common_chart)
    (h_exists_negligible_integer_open_of_dimension_gap := @TwoComponentMass.exists_negligible_integer_open_of_dimension_gap)
    (h_mass_one_of_equiv_principal_opens := @TwoComponentMass.mass_one_of_equiv_principal_opens)
    (h_charZero_domain_transfer_of_positive_uniform_mass := @TwoComponentMass.charZero_domain_transfer_of_positive_uniform_mass)
    (h_prime_characteristic_domain_transfer := @PrimeEndgame.prime_characteristic_domain_transfer)

end ProfiniteDomain

#print axioms ProfiniteDomain.TwoComponentMass.uniform_arithmetic_domain_mass
#print axioms ProfiniteDomain.profinite_completion_domain_transfer
