module

public import LocalComponentDimension
public import FiniteTypeDecomposition

@[expose] public section

namespace ProfiniteDomain.Components

variable {A : Type*} [CommRing A]

/-- Uniform ambient dimension at closed points implies equidimensionality
provided each integral component has its global dimension at its closed points. -/
theorem equidimensional_of_closedPoint_dimension [IsNoetherianRing A] [IsJacobsonRing A]
    (d : WithBot ℕ∞)
    (ambient : ∀ m : MaximalSpectrum A,
      ringKrullDim (Localization.AtPrime m.toPrimeSpectrum.asIdeal) = d)
    (integralDimensionFormula : ∀ (P : minimalPrimes A) (n : MaximalSpectrum (A ⧸ P.1)),
      ringKrullDim (Localization.AtPrime n.toPrimeSpectrum.asIdeal) = ringKrullDim (A ⧸ P.1))
    (P : minimalPrimes A) : ringKrullDim (A ⧸ P.1) = d := by
  have hone : (1 : A) ∉ P.1 := fun h => P.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨m, hPm, _, heq⟩ := exists_closedPoint_with_component_dimension P 1 hone
  let n : MaximalSpectrum (A ⧸ P.1) :=
    ⟨m.asIdeal.map (Ideal.Quotient.mk P.1),
     Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa using hPm)⟩
  exact (integralDimensionFormula P n).symm.trans (heq.symm.trans (ambient m))

end ProfiniteDomain.Components

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- Component dimension transfer separates the two classical dimension inputs
from the reconstruction of closed points. The first input computes local
dimension at closed points of the integral schemes in question. The second
computes the dimension of each completed stalk. -/
theorem componentDimension_eq_of_localFormulas (e : profCompl R ≃+* profCompl S)
    (sourceDimension : ∀ r : MaximalSpectrum R,
      ringKrullDim (Localization.AtPrime r.toPrimeSpectrum.asIdeal) = ringKrullDim R)
    (componentDimension : ∀ (P : minimalPrimes S) (n : MaximalSpectrum (S ⧸ P.1)),
      ringKrullDim (Localization.AtPrime n.toPrimeSpectrum.asIdeal) = ringKrullDim (S ⧸ P.1))
    (sourceCompletion : ∀ r : MaximalSpectrum R,
      ringKrullDim (Completed r) = ringKrullDim (Localization.AtPrime r.toPrimeSpectrum.asIdeal))
    (targetCompletion : ∀ s : MaximalSpectrum S,
      ringKrullDim (Completed s) = ringKrullDim (Localization.AtPrime s.toPrimeSpectrum.asIdeal))
    (P : minimalPrimes S) : ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ) (B := S)
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  apply Components.equidimensional_of_closedPoint_dimension (ringKrullDim R) _ componentDimension P
  intro s
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  obtain ⟨r, rfl⟩ := σ.surjective s
  obtain ⟨g⟩ := (hσ r).1
  exact (targetCompletion (σ r)).symm.trans
    ((ringKrullDim_eq_of_ringEquiv g).symm.trans ((sourceCompletion r).trans (sourceDimension r)))

end ProfiniteDomain.Decomposition
