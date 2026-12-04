import CanonicalDefinitions
import Mathlib.Algebra.Ring.Equiv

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

#print axioms ProfiniteDomainResearch.projection_toCompletion
#print axioms ProfiniteDomainResearch.fromFiniteCompletion_toCompletion
#print axioms ProfiniteDomainResearch.toCompletion_fromFiniteCompletion
#print axioms ProfiniteDomainResearch.finiteCompletionEquiv
#print axioms ProfiniteDomainResearch.finite_domain_transfer
