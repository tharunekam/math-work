import FiveClassNorm

open scoped nonZeroDivisors

namespace BealCM.FiveFibre.ProjectiveCorrespondence
noncomputable section

variable {R S L : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Field L] [Algebra S L] [IsFractionRing S L]

/-- An exact split fractional-ideal factorization pushes forward
through the genuine relative class norm, with the complete boundary
class retained. -/
theorem split_fractional_class_norm
    (I H : (FractionalIdeal S⁰ L)ˣ) (p₀ p₁ : (Ideal S)⁰)
    (factorization : (I : FractionalIdeal S⁰ L) =
      (p₀.val : FractionalIdeal S⁰ L) *
        (p₁.val : FractionalIdeal S⁰ L) * (H : FractionalIdeal S⁰ L)⁻¹) :
    classNorm R S (ClassGroup.mk L I) =
      ClassGroup.mk0 (nonzeroIdealNorm R S p₀) *
        ClassGroup.mk0 (nonzeroIdealNorm R S p₁) *
        (classNorm R S (ClassGroup.mk L H))⁻¹ := by
  have units : I = FractionalIdeal.mk0 L p₀ * FractionalIdeal.mk0 L p₁ * H⁻¹ := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_inv_eq_inv_val,
      FractionalIdeal.coe_mk0] using factorization
  rw [units, map_mul, map_mul, map_inv, ClassGroup.mk_mk0, ClassGroup.mk_mk0,
    map_mul, map_mul, map_inv, classNorm_integral, classNorm_integral]

/-- Any genuine class specialization that kills the full boundary
norm sends the split point class to the product of its two actual
norm-prime classes. -/
theorem specialized_split_fractional_class_norm
    {G : Type*} [CommGroup G]
    (specialize : ClassGroup R →* G)
    (I H : (FractionalIdeal S⁰ L)ˣ) (p₀ p₁ : (Ideal S)⁰)
    (factorization : (I : FractionalIdeal S⁰ L) =
      (p₀.val : FractionalIdeal S⁰ L) *
        (p₁.val : FractionalIdeal S⁰ L) * (H : FractionalIdeal S⁰ L)⁻¹)
    (boundary : specialize (classNorm R S (ClassGroup.mk L H)) = 1) :
    specialize (classNorm R S (ClassGroup.mk L I)) =
      specialize (ClassGroup.mk0 (nonzeroIdealNorm R S p₀)) *
        specialize (ClassGroup.mk0 (nonzeroIdealNorm R S p₁)) := by
  rw [split_fractional_class_norm I H p₀ p₁ factorization,
    map_mul, map_mul, map_inv, boundary, inv_one, mul_one]

#print axioms split_fractional_class_norm
#print axioms specialized_split_fractional_class_norm

end
end BealCM.FiveFibre.ProjectiveCorrespondence
