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

namespace ProfiniteDomain.TwoComponentMass

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open NumberField Polynomial Filter Topology
open ProfiniteDomain Components Decomposition RealPointMass PointBounds

/-- Uniform positive-dimensional closed stalks rule out number-field fraction
field, by comparing integer opens with the one-dimensional ring of integers. -/
theorem not_number_field_of_uniform_dimension (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] (d : ℕ)
    (hu : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ((d+1)+1 : ℕ)) :
    ¬ NumberField (FractionRing A) := by
  intro hf
  letI : NumberField (FractionRing A) := hf
  let O := RingOfIntegers (FractionRing A)
  obtain ⟨z,hz,⟨e⟩⟩ := Spreading.exists_numberRing_integer_open A (FractionRing A)
  let T := Localization.Away (z : O)
  have hzO : (z : O) ≠ 0 := Int.cast_ne_zero.mpr hz
  let hreg := powers_le_nonZeroDivisors_of_noZeroDivisors hzO
  letI : IsDomain T := IsLocalization.Away.isDomain _ hzO
  letI : IsDedekindDomain T := IsLocalization.isDedekindDomain O hreg T
  have hlo := (principal_open_dimension_of_uniform_closed_stalks A (((d+1)+1 : ℕ) : WithBot ℕ∞)
    hu (z : A) (Int.cast_ne_zero.mpr hz)).2
  have hle : ringKrullDim T ≤ 1 := Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 T)
  rw [← ringKrullDim_eq_of_ringEquiv e, hlo] at hle
  have hnat : d+1+1 ≤ 1 := by exact_mod_cast hle
  omega

/-- Transfer the model's unit mass back to the source, reversing the open chart while both rings are abstract. -/
private theorem integer_open_mass_from_model_chart
    {X Y : Type} [CommRing X] [CommRing Y] [IsDomain X] [IsDomain Y]
    [Algebra.FiniteType ℤ X] [Algebra.FiniteType ℤ Y] (D : ℕ)
    (hX : ringKrullDim X = D) (hY : ringKrullDim Y = D)
    (x : X) (hx : x ≠ 0) (y : Y) (hy : y ≠ 0)
    (e : Localization.Away x ≃+* Localization.Away y)
    (mass : ∀ w : ℤ, w ≠ 0 → Tendsto (normalizedMass (Localization.Away (w : Y)) D)
      (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : X)) D)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  exact exists_integer_open_mass_of_common_chart (A := Y) (B := X)
    exists_negligible_integer_open_of_dimension_gap mass_one_of_equiv_principal_opens
    D hY hX y hy x hx (RingEquiv.symm e) mass

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The intrinsic leading closed-point mass is one on a nonempty integer open
of any positive-relative-dimensional arithmetic domain with uniform closed height. -/
theorem uniform_arithmetic_domain_mass (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] (d : ℕ)
    (hd : ringKrullDim A = ((d+1)+1 : ℕ))
    (hu : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ((d+1)+1 : ℕ)) :
    ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : A)) ((d+1)+1))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let K := FractionRing A
  let k := algebraicClosure ℚ K
  have hn := not_number_field_of_uniform_dimension A d hu
  letI : NumberField k := FiniteConstants.numberField_constants_of_finiteType_int A K
  obtain ⟨n,t,y,P,_,hP,hker,_,hgen,E,_,_,p,hind,hpar,habs⟩ :=
    exists_arithmetic_primitive_model_with_generic_plane A K hn
  obtain ⟨s,hs,Q,hQ,hdom,⟨α,hfrac⟩,z,hz,C,hC,hbound⟩ :=
    exists_integral_bertini_model_of_primitive_data k K t y P hP hker hgen E p hind hpar habs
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
  obtain ⟨a,b,ha,hb,⟨e⟩⟩ := Spreading.common_integer_principal_open_of_same_fraction_field A B K
  obtain ⟨hcl,hdB,_⟩ := number_ring_monic_quotient_dimensions k s hs (n+1) Q hQ
  have heq := dimension_eq_of_common_principal_open a ha b hb e
    (fun m => (hu m).trans hd.symm) (((n+1)+1 : ℕ) : WithBot ℕ∞) hcl
  have hnat : ((d+1)+1 : ℕ) = (n+1)+1 := by exact_mod_cast (hd.symm.trans heq)
  have mass : ∀ w : ℤ, w ≠ 0 → Tendsto (normalizedMass (Localization.Away (w : B)) ((n+1)+1))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro w hw
    have h := ArithmeticGlobalMass.localized_monic_model_all_open_mass_one k s hs (n+1) Q hQ z hz C hC hbound w hw
    rw [RealPointMass.normalizedMass_succ_eq_model_mass]
    exact h
  rw [hnat]
  letI : DistribMulAction B B := (show Module B B from Semiring.toModule).toDistribMulAction
  exact integer_open_mass_from_model_chart (X := A) (Y := B)
    ((n+1)+1) heq hdB a ha b hb e mass

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain

open OMA.S_mo_361229

/-- Domain transfer for abstractly isomorphic profinite completions of arbitrary
finite-type commutative rings over the integers. -/
theorem profinite_completion_domain_transfer : ∀ (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂],
    Algebra.FiniteType ℤ R₁ → Algebra.FiniteType ℤ R₂ →
    Nonempty (profCompl R₁ ≃+* profCompl R₂) → IsDomain R₁ → IsDomain R₂ := by
  intro R S _ _ hR hS he hr
  letI : Algebra.FiniteType ℤ R := hR
  letI : Algebra.FiniteType ℤ S := hS
  letI : IsDomain R := hr
  obtain ⟨e⟩ := he
  rcases CharP.exists' R with hc | ⟨p,hp,hc⟩
  · letI : CharZero R := hc
    exact TwoComponentMass.charZero_domain_transfer_of_positive_uniform_mass
      TwoComponentMass.uniform_arithmetic_domain_mass e
  · letI : Fact p.Prime := hp
    letI : CharP R p := hc
    exact PrimeEndgame.prime_characteristic_domain_transfer p R S e hr

end ProfiniteDomain
-- Lean must identify the type of the compiled proof with the pinned original proposition.
example :
    (type_of% @_root_.ProfiniteDomain.profinite_completion_domain_transfer) =
      (type_of% @_root_.OMA.S_mo_361229.main) := rfl

-- The proof itself must inhabit that proposition using its fully qualified declaration name.
example : type_of% @_root_.OMA.S_mo_361229.main :=
  @_root_.ProfiniteDomain.profinite_completion_domain_transfer

#print axioms ProfiniteDomain.TwoComponentMass.uniform_arithmetic_domain_mass
#print axioms ProfiniteDomain.profinite_completion_domain_transfer
