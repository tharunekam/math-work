module

public import CompletionDecompositionCore
public import ClosedPointFactors
public import PointsOfNorm

@[expose] public section

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [hNR : IsNoetherianRing R] [hNS : IsNoetherianRing S]
variable (hR : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
variable (hS : ∀ m : MaximalSpectrum S, Finite (S ⧸ m.1))

include hR hS hNR hNS

/-- An abstract isomorphism of profinite completions matches closed points, identifying
the complete local ring and the original residue field at each pair of points. -/
theorem exists_closedPointMatching_of_finiteResidues (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let f := ((profiniteEquivCompletedStalks hR).symm.trans e).trans (profiniteEquivCompletedStalks hS)
  let σ := LocalFactors.indexEquiv (Completed (R := R)) (Completed (R := S)) f
  refine ⟨σ, fun m => ?_⟩
  let g : Completed m ≃+* Completed (σ m) :=
    LocalFactors.factorEquiv (Completed (R := R)) (Completed (R := S)) f m
  exact ⟨⟨g⟩, ⟨((closedResidueEquiv m).trans
    (IsLocalRing.ResidueField.mapEquiv g)).trans (closedResidueEquiv (σ m)).symm⟩⟩

/-- Abstractly isomorphic completions give the same closed-point counts at
every residue-field cardinality (the coefficients determining the Euler factors). -/
theorem closedPointsOfNorm_equiv_of_finiteResidues (e : profCompl R ≃+* profCompl S) (q : ℕ) :
    Nonempty ({m : MaximalSpectrum R // Nat.card (R ⧸ m.1) = q} ≃
      {n : MaximalSpectrum S // Nat.card (S ⧸ n.1) = q}) := by
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching_of_finiteResidues hR hS e
  have hcard (m : MaximalSpectrum R) : Nat.card (R ⧸ m.1) = Nat.card (S ⧸ (σ m).1) := by
    obtain ⟨g⟩ := (hσ m).2
    exact Nat.card_congr g.toEquiv
  exact ⟨σ.subtypeEquiv (fun m => by rw [hcard])⟩

#print axioms exists_closedPointMatching_of_finiteResidues
#print axioms closedPointsOfNorm_equiv_of_finiteResidues

end ProfiniteDomain.Decomposition
