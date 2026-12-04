module

public import LocalComponentDimension
public import CompletionLocalDimension
public import FiniteTypeDecomposition

@[expose] public section

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- Abstract profinite completion determines the dimensions of the local rings
at corresponding closed points of a finitely generated integer algebra. -/
theorem exists_matching_localDimensions (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S,
      ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  refine ⟨σ, fun r => ?_⟩
  obtain ⟨g⟩ := (hσ r).1
  exact Components.localDimension_eq_of_completionEquiv (Stalk r) (Stalk (σ r)) g

private theorem globalDimension_le_of_matching {A B : Type} [CommRing A] [CommRing B]
    (σ : MaximalSpectrum A → MaximalSpectrum B)
    (h : ∀ r, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r))) :
    ringKrullDim A ≤ ringKrullDim B := by
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro M hm
  let r : MaximalSpectrum A := ⟨M, hm⟩
  let : M.IsPrime := hm.isPrime
  calc
    (M.height : WithBot ℕ∞) = ringKrullDim (Stalk r) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height M (Stalk r)).symm
    _ = ringKrullDim (Stalk (σ r)) := h r
    _ = (σ r).asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top (σ r).isMaximal.ne_top

/-- The global Krull dimension is determined by the abstract profinite completion. -/
theorem globalDimension_eq_of_profiniteEquiv (e : profCompl R ≃+* profCompl S) :
    ringKrullDim R = ringKrullDim S := by
  obtain ⟨σ, h⟩ := exists_matching_localDimensions e
  refine le_antisymm (globalDimension_le_of_matching σ h) (globalDimension_le_of_matching σ.symm ?_)
  intro s
  obtain ⟨r, rfl⟩ := σ.surjective s
  rw [Equiv.symm_apply_apply]
  exact (h r).symm

/-- Uniform dimension at source closed points suffices for target component
equidimensionality. The private closed point gives the lower bound, and the
algebraically recovered global dimension gives the upper bound. -/
theorem componentDimension_eq_of_sourceClosedDimensions (e : profCompl R ≃+* profCompl S)
    (hd : ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim R)
    (P : minimalPrimes S) : ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ) (B := S)
  refine le_antisymm ((ringKrullDim_quotient_le P.1).trans_eq (globalDimension_eq_of_profiniteEquiv e).symm) ?_
  have h1 : (1 : S) ∉ P.1 := fun h => P.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨s, hPs, _, heq⟩ := Components.exists_closedPoint_with_component_dimension P 1 h1
  obtain ⟨σ, hσ⟩ := exists_matching_localDimensions e
  obtain ⟨r, rfl⟩ := σ.surjective s
  let q := Components.quotientPoint P.1 (σ r).toPrimeSpectrum hPs
  calc
    ringKrullDim R = ringKrullDim (Stalk r) := (hd r).symm
    _ = ringKrullDim (Stalk (σ r)) := hσ r
    _ = ringKrullDim (Localization.AtPrime q.asIdeal) := heq
    _ = q.asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim (S ⧸ P.1) := Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top

end ProfiniteDomain.Decomposition
