import OMAStatements.S_mo_361229

namespace ProfiniteDomainResearch

open OMA.S_mo_361229

/-- The canonical map to the registered compatible-family completion. -/
def toCompletion (R : Type) [CommRing R] : R →+* profCompl R where
  toFun r := ⟨fun I => Ideal.Quotient.mk I.1 r, by
    intro I J h
    exact Ideal.Quotient.factor_mk h r⟩
  map_one' := by rfl
  map_mul' _ _ := by rfl
  map_zero' := by rfl
  map_add' _ _ := by rfl

/-- Projection to an actual finite quotient from the registered inverse limit. -/
def projection (R : Type) [CommRing R] (I : FinIdeal R) : profCompl R →+* R ⧸ I.1 where
  toFun f := f.1 I
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem projection_toCompletion (R : Type) [CommRing R] (I : FinIdeal R) (r : R) :
    projection R I (toCompletion R r) = Ideal.Quotient.mk I.1 r := rfl

def zeroFiniteIdeal (R : Type) [CommRing R] [Finite R] : FinIdeal R :=
  ⟨⊥, Finite.of_surjective (Ideal.Quotient.mk (⊥ : Ideal R)) Ideal.Quotient.mk_surjective⟩

def fromFiniteCompletion (R : Type) [CommRing R] [Finite R] : profCompl R →+* R :=
  (RingEquiv.quotientBot R).toRingHom.comp (projection R (zeroFiniteIdeal R))

theorem fromFiniteCompletion_toCompletion (R : Type) [CommRing R] [Finite R] (r : R) :
    fromFiniteCompletion R (toCompletion R r) = r := by
  exact RingEquiv.quotientBot_mk r

theorem toCompletion_fromFiniteCompletion (R : Type) [CommRing R] [Finite R]
    (f : profCompl R) : toCompletion R (fromFiniteCompletion R f) = f := by
  apply Subtype.ext
  funext I
  change Ideal.Quotient.mk I.1 ((RingEquiv.quotientBot R) (f.1 (zeroFiniteIdeal R))) = f.1 I
  have hquot (x : R ⧸ (⊥ : Ideal R)) :
      Ideal.Quotient.mk I.1 ((RingEquiv.quotientBot R) x) =
        Ideal.Quotient.factor (bot_le : (⊥ : Ideal R) ≤ I.1) x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  exact (hquot (f.1 (zeroFiniteIdeal R))).trans (f.2 (zeroFiniteIdeal R) I bot_le)

/-- For a finite ring, the registered completion is canonically the original ring. -/
noncomputable def finiteCompletionEquiv (R : Type) [CommRing R] [Finite R] : R ≃+* profCompl R :=
  RingEquiv.ofBijective (toCompletion R)
    ⟨Function.LeftInverse.injective (fromFiniteCompletion_toCompletion R),
      Function.RightInverse.surjective (toCompletion_fromFiniteCompletion R)⟩

/-- The full profinite-domain implication when both input rings are finite. -/
theorem finite_domain_transfer (R S : Type) [CommRing R] [CommRing S] [Finite R] [Finite S]
    (e : profCompl R ≃+* profCompl S) [IsDomain R] : IsDomain S := by
  let rs : R ≃+* S := ((finiteCompletionEquiv R).trans e).trans (finiteCompletionEquiv S).symm
  exact rs.symm.isDomain

end ProfiniteDomainResearch

namespace ProfiniteDomain.Arithmetic

theorem int_jacobson_bot : Ideal.jacobson (⊥ : Ideal ℤ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hu := (Ideal.mem_jacobson_bot.mp hx) x
  rcases Int.isUnit_iff.mp hu with h | h
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg x]

theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    exact int_jacobson_bot
  · let : P.IsMaximal := hP.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field which is a finite integer module must be a finite field. -/
theorem finite_field_of_finite_int_module (K : Type*) [Field K] [Module.Finite ℤ K] :
    Finite K := by
  have hchar : ringChar K ≠ 0 := by
    intro h
    let : CharP K 0 := h ▸ (inferInstance : CharP K (ringChar K))
    let : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ K)
        (Field.toIsField K))
  let : NeZero (ringChar K) := ⟨hchar⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

/-- The arithmetic Nullstellensatz in the finite-field form needed by the completion argument. -/
theorem finite_field_of_finiteType_int (K : Type*) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  let : IsJacobsonRing ℤ := int_isJacobsonRing
  let : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact finite_field_of_finite_int_module K

/-- Every closed residue field of a finite-type integer algebra is finite. -/
theorem finite_closed_residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (m : MaximalSpectrum R) : Finite (R ⧸ m.1) := by
  let := Ideal.Quotient.field m.1
  refine @finite_field_of_finiteType_int (R ⧸ m.1) (Ideal.Quotient.field m.1) ?_
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mk m.1).toIntAlgHom
    Ideal.Quotient.mk_surjective


end ProfiniteDomain.Arithmetic

namespace ProfiniteDomainResearch

open OMA.S_mo_361229

/-- If all maximal residue fields of a Noetherian ring are finite, its finite quotients
separate elements. The map here is the diagonal into the registered inverse limit. -/
theorem toCompletion_injective_of_finite_residues (R : Type) [CommRing R] [IsNoetherianRing R]
    (residue : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1)) :
    Function.Injective (toCompletion R) := by
  intro x y hxy
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  let A := Localization.AtPrime m.1
  let M := IsLocalRing.maximalIdeal A
  change algebraMap R A x = algebraMap R A y
  apply AdicCompletion.of_injective M A
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [AdicCompletion.evalₐ_of]
  letI : Finite (R ⧸ m.1) := residue m
  let J : FinIdeal R := ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩
  have hJ : Ideal.Quotient.mk (m.1 ^ n) x = Ideal.Quotient.mk (m.1 ^ n) y :=
    congrArg (projection R J) hxy
  simpa only [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk] using
    congrArg (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 A n) hJ

/-- Finite-type integer algebras embed into their registered profinite completions. -/
theorem toCompletion_injective_of_finiteType (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    Function.Injective (toCompletion R) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact toCompletion_injective_of_finite_residues R (ProfiniteDomain.Arithmetic.finite_closed_residue R)

/-- Finiteness of the registered completion detects finiteness of a finite-type integer algebra. -/
theorem finite_of_finite_completion (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [Finite (profCompl R)] : Finite R :=
  Finite.of_injective (toCompletion R) (toCompletion_injective_of_finiteType R)

/-- Any finite ring is determined, among finite-type integer algebras, by its completion. -/
noncomputable def ringEquiv_of_finite_source (R S : Type) [CommRing R] [CommRing S]
    [Finite R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S) : R ≃+* S := by
  letI : Finite (profCompl R) :=
    Finite.of_surjective (finiteCompletionEquiv R) (finiteCompletionEquiv R).surjective
  letI : Finite (profCompl S) := Finite.of_surjective e e.surjective
  letI : Finite S := finite_of_finite_completion S
  exact ((finiteCompletionEquiv R).trans e).trans (finiteCompletionEquiv S).symm

/-- The registered domain-transfer implication when only the source is assumed finite. -/
theorem finite_source_domain_transfer (R S : Type) [CommRing R] [CommRing S] [Finite R]
    (fg : Algebra.FiniteType ℤ S) (equiv : Nonempty (profCompl R ≃+* profCompl S))
    (domain : IsDomain R) : IsDomain S := by
  letI : Algebra.FiniteType ℤ S := fg
  letI : IsDomain R := domain
  obtain ⟨e⟩ := equiv
  exact (ringEquiv_of_finite_source R S e).symm.isDomain

end ProfiniteDomainResearch

#print axioms ProfiniteDomainResearch.toCompletion_injective_of_finite_residues
#print axioms ProfiniteDomainResearch.toCompletion_injective_of_finiteType
#print axioms ProfiniteDomainResearch.finite_of_finite_completion
#print axioms ProfiniteDomainResearch.ringEquiv_of_finite_source
#print axioms ProfiniteDomainResearch.finite_source_domain_transfer
