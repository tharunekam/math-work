module

public import TwoComponentMass
public import ArithmeticOpenData
public import IntegerOpenCharacteristics
public import AllCharacteristics

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.Components
open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.RealPointMass
open Filter Topology

/-- Integer algebra structures are unique; finite generation can be transported to
the canonical structure used in a theorem quantified over arbitrary rings. -/
theorem canonical_int_finiteType (A : Type) [CommRing A] (u : Algebra ℤ A)
    (h : @Algebra.FiniteType ℤ A _ _ u) :
    @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A) :=
  (Subsingleton.elim u (Ring.toIntAlgebra A)) ▸ h

/-- A quotient of a finite-type integer algebra is finite type for its unique
integer algebra structure, including localized models with multiple instances. -/
theorem quotient_int_finiteType (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (I : Ideal A) (u : Algebra ℤ (A ⧸ I)) : @Algebra.FiniteType ℤ (A ⧸ I) _ _ u := by
  let v : Algebra ℤ (A ⧸ I) := Ring.toIntAlgebra (A ⧸ I)
  have h : @Algebra.FiniteType ℤ (A ⧸ I) _ _ v :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mk I).toIntAlgHom Ideal.Quotient.mk_surjective
  exact (Subsingleton.elim v u) ▸ h

/-- A principal open meeting a minimal component has the full ambient
closed-point dimension when those dimensions are uniform. A private closed
point can be selected inside the prescribed open. -/
theorem component_open_dimension (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (D : WithBot ℕ∞) (hD : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = D)
    (Q : minimalPrimes A) (hQ : ringKrullDim (A ⧸ Q.1) = D) (a : A) (ha : a ∉ Q.1) :
    ringKrullDim (Localization.Away (Ideal.Quotient.mk Q.1 a)) = D := by
  let B := A ⧸ Q.1
  let b := Ideal.Quotient.mk Q.1 a
  let C := Localization.Away b
  letI ftB : Algebra.FiniteType ℤ B := quotient_int_finiteType A Q.1 _
  letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := canonical_int_finiteType B _ ftB
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  letI : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ) (B := A)
  let u := closedPointsLocalizedEquiv B b
  have hglobal {T : Type} [CommRing T] (m : MaximalSpectrum T) :
      ringKrullDim (Stalk m) ≤ ringKrullDim T :=
    (IsLocalization.AtPrime.ringKrullDim_eq_height m.asIdeal (Stalk m)).le.trans
      (Ideal.height_le_ringKrullDim_of_ne_top m.isMaximal.ne_top)
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro m hm
    let v : MaximalSpectrum C := ⟨m, hm⟩
    letI : m.IsPrime := hm.isPrime
    exact (IsLocalization.AtPrime.ringKrullDim_eq_height m (Stalk v)).symm.le.trans
      ((localizedClosedDimension B b v).le.trans ((hglobal (u v).1).trans hQ.le))
  · obtain ⟨s, hQs, has, heq⟩ := exists_closedPoint_with_component_dimension Q a ha
    let q := (quotientClosedPointsEquiv A Q.1).symm ⟨s, hQs⟩
    have hbq : b ∉ q.asIdeal := by
      intro h
      have h' : a ∈ (s.asIdeal.map (Ideal.Quotient.mk Q.1)).comap (Ideal.Quotient.mk Q.1) := h
      exact has (Ideal.comap_map_mk hQs ▸ h')
    let v := u.symm ⟨q, hbq⟩
    have huv : (u v).1 = q := congrArg Subtype.val (u.apply_symm_apply ⟨q, hbq⟩)
    calc
      D = ringKrullDim (Stalk s) := (hD s).symm
      _ = ringKrullDim (Stalk q) := heq
      _ = ringKrullDim (Stalk (u v).1) := congrArg (fun m : MaximalSpectrum B => ringKrullDim (Stalk m)) huv.symm
      _ = ringKrullDim (Stalk v) := (localizedClosedDimension B b v).symm
      _ ≤ ringKrullDim C := hglobal v

/-- The characteristic-zero case of the registered transfer follows from
the unit closed-point leading coefficient for finite-type arithmetic
domains at their intrinsic Krull dimension. No asymptotic for a reducible
ring is needed as input. -/
theorem charZero_domain_transfer_of_domain_mass
    (massOne : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
      (d : ℕ), ringKrullDim A = (d + 1 : ℕ) →
        Tendsto (normalizedMass A (d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S) :
    IsDomain S := by
  obtain ⟨z, hz, d, _, hdim, hlocal, hcomp, _⟩ := exists_arithmetic_open_data e
  let T := Localization.Away (z : R)
  let A := Localization.Away (z : S)
  have hzR : (z : R) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hpow := powers_le_nonZeroDivisors_of_noZeroDivisors hzR
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hpow
  letI : CharZero T := (RingHom.charZero_iff (ϕ := algebraMap R T)
    (IsLocalization.injective T hpow)).mp inferInstance
  letI ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra T) := canonical_int_finiteType T _ ftT
  letI ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A) := canonical_int_finiteType A _ ftA
  letI : IsReduced S := Reducedness.reduced_of_exact_completion_equiv e
  obtain ⟨σ, hσ⟩ := exists_localized_matching_dimensions e z
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal T) bot_ne_top
  letI : Nontrivial A := (σ ⟨M, hM⟩).toPrimeSpectrum.nontrivial
  have uniform (s : MaximalSpectrum A) : ringKrullDim (Stalk s) = (d + 1 : ℕ) := by
    obtain ⟨r, rfl⟩ := σ.surjective s
    exact (hσ r).symm.trans ((hlocal r).trans hdim)
  have hA := massOne T d hdim
  rw [normalizedMass_integer_open_eq e z (d + 1)] at hA
  apply domain_of_target_integer_open e z hzR
  apply isDomain_of_component_mass A (d + 1) hA
  · intro P
    letI : P.1.IsPrime := P.property.1.1
    letI : CharZero (A ⧸ P.1) := target_integer_open_component_charZero e z P
    letI ftP : Algebra.FiniteType ℤ (A ⧸ P.1) := quotient_int_finiteType A P.1 _
    letI : @Algebra.FiniteType ℤ (A ⧸ P.1) _ _ (Ring.toIntAlgebra (A ⧸ P.1)) := canonical_int_finiteType (A ⧸ P.1) _ ftP
    exact massOne _ d (hcomp P)
  · intro Q a ha
    let B := A ⧸ Q.1
    let b := Ideal.Quotient.mk Q.1 a
    let C := Localization.Away b
    letI : Q.1.IsPrime := Q.property.1.1
    letI : CharZero B := target_integer_open_component_charZero e z Q
    letI ftB : Algebra.FiniteType ℤ B := quotient_int_finiteType A Q.1 _
    letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := canonical_int_finiteType B _ ftB
    have hb : b ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hbp := powers_le_nonZeroDivisors_of_noZeroDivisors hb
    letI : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hbp
    letI : CharZero C := (RingHom.charZero_iff (ϕ := algebraMap B C)
      (IsLocalization.injective C hbp)).mp inferInstance
    letI ftC : Algebra.FiniteType ℤ C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
    letI : @Algebra.FiniteType ℤ C _ _ (Ring.toIntAlgebra C) := canonical_int_finiteType C _ ftC
    exact massOne C d (component_open_dimension A _ uniform Q (hcomp Q) a ha)

end ProfiniteDomain.TwoComponentMass
