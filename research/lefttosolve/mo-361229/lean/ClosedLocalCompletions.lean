import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace ClosedLocalCompletions

variable (R : Type*) [CommRing R]

/-- The completion of the stalk at a closed point in its maximal ideal. -/
abbrev CompletedStalk (m : MaximalSpectrum R) :=
  AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m.1))
    (Localization.AtPrime m.1)

/-- The canonical map to the product of the completed stalks at all closed points. -/
noncomputable def toCompletedStalks : R →+* ∀ m : MaximalSpectrum R, CompletedStalk R m :=
  RingHom.pi fun m ↦ (algebraMap (Localization.AtPrime m.1) (CompletedStalk R m)).comp
    (algebraMap R (Localization.AtPrime m.1))

/-- Noetherianity suffices for closed-point completions to detect every element. -/
theorem toCompletedStalks_injective [IsNoetherianRing R] :
    Function.Injective (toCompletedStalks R) := by
  intro x y h
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  apply AdicCompletion.of_injective (IsLocalRing.maximalIdeal (Localization.AtPrime m.1))
    (Localization.AtPrime m.1)
  exact congrFun h m

/-- Nilpotents are detected in the completed stalks, even when the ring is reducible. -/
theorem reduced_of_completedStalks [IsNoetherianRing R]
    (h : ∀ m : MaximalSpectrum R, IsReduced (CompletedStalk R m)) : IsReduced R := by
  let (m : MaximalSpectrum R) : IsReduced (CompletedStalk R m) := h m
  exact isReduced_of_injective (toCompletedStalks R) (toCompletedStalks_injective R)

/-- An abstract isomorphism of the completed-stalk products transmits reducedness to the
second original ring. Only the second ring needs to inject into its product. -/
theorem reduced_of_equiv_completedStalks (S : Type*) [CommRing S] [IsNoetherianRing S]
    (e : (∀ m : MaximalSpectrum R, CompletedStalk R m) ≃+*
      (∀ n : MaximalSpectrum S, CompletedStalk S n))
    (h : ∀ m : MaximalSpectrum R, IsReduced (CompletedStalk R m)) : IsReduced S := by
  let (m : MaximalSpectrum R) : IsReduced (CompletedStalk R m) := h m
  let f := e.symm.toRingHom.comp (toCompletedStalks S)
  exact isReduced_of_injective f (e.symm.injective.comp (toCompletedStalks_injective S))

/-- Irreducibility of the prime spectrum, together with reducedness, characterizes domains. -/
theorem domain_iff_reduced_irreducible :
    IsDomain R ↔ IsReduced R ∧ IrreducibleSpace (PrimeSpectrum R) := by
  constructor
  · intro h
    let : IsDomain R := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hr, hi⟩
    have hp := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hi
    rw [nilradical_eq_bot_iff.mpr hr] at hp
    exact (RingEquiv.quotientBot R).isDomain_iff.mp
      ((Ideal.Quotient.isDomain_iff_prime (⊥ : Ideal R)).mpr hp)

theorem domain_of_reduced_completedStalks [IsNoetherianRing R]
    (h : ∀ m : MaximalSpectrum R, IsReduced (CompletedStalk R m))
    (hi : IrreducibleSpace (PrimeSpectrum R)) : IsDomain R :=
  (domain_iff_reduced_irreducible R).mpr ⟨reduced_of_completedStalks R h, hi⟩

#print axioms toCompletedStalks_injective
#print axioms reduced_of_completedStalks
#print axioms reduced_of_equiv_completedStalks
#print axioms domain_iff_reduced_irreducible
#print axioms domain_of_reduced_completedStalks

end ClosedLocalCompletions
