import FiniteTypeEquivalence

namespace ProfiniteDomainResearch

open OMA.S_mo_361229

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
  let : Finite (R ⧸ m.1) := residue m
  let J : FinIdeal R := ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩
  have hJ : Ideal.Quotient.mk (m.1 ^ n) x = Ideal.Quotient.mk (m.1 ^ n) y :=
    congrArg (projection R J) hxy
  simpa only [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk] using
    congrArg (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 A n) hJ

/-- Finite-type integer algebras embed into their registered profinite completions. -/
theorem toCompletion_injective_of_finiteType (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    Function.Injective (toCompletion R) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact toCompletion_injective_of_finite_residues R (ProfiniteDomain.Arithmetic.finite_closed_residue R)


end ProfiniteDomainResearch
