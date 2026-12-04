import LocalFactors
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace ProfiniteDomain.LocalFactors

variable {ι κ : Type*}
variable (R : ι → Type*) (S : κ → Type*)
variable [∀ i, CommRing (R i)] [∀ j, CommRing (S j)]
variable [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)]
variable (φ : (∀ i, R i) ≃+* (∀ j, S j))

/-- The matched factors have isomorphic residue fields. -/
noncomputable def residueFieldEquiv (i : ι) :
    IsLocalRing.ResidueField (R i) ≃+* IsLocalRing.ResidueField (S (indexEquiv R S φ i)) :=
  IsLocalRing.ResidueField.mapEquiv (factorEquiv R S φ i)

/-- In particular finite residue fields have the same cardinality. -/
theorem residueField_card_eq (i : ι) :
    Nat.card (IsLocalRing.ResidueField (R i)) =
      Nat.card (IsLocalRing.ResidueField (S (indexEquiv R S φ i))) :=
  Nat.card_congr (residueFieldEquiv R S φ i).toEquiv

/-- The matched local rings have the same Krull dimension. -/
theorem factor_krullDim_eq (i : ι) :
    ringKrullDim (R i) = ringKrullDim (S (indexEquiv R S φ i)) :=
  ringKrullDim_eq_of_ringEquiv (factorEquiv R S φ i)

end ProfiniteDomain.LocalFactors

#print axioms ProfiniteDomain.LocalFactors.residueField_card_eq
#print axioms ProfiniteDomain.LocalFactors.factor_krullDim_eq
