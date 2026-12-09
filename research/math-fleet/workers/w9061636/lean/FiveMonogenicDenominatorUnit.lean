import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace BealCM.FiveFibre.ProjectiveCorrespondence

/-- The conjugate linear factor gives the actual quadratic norm as
an identity in any algebra satisfying the monic quadratic equation. -/
theorem quadratic_linear_product
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (θ : S) (b c a d : R)
    (relation : θ ^ 2 + algebraMap R S b * θ + algebraMap R S c = 0) :
    (algebraMap R S a + algebraMap R S d * θ) *
      (algebraMap R S a - algebraMap R S b * algebraMap R S d -
        algebraMap R S d * θ) =
      algebraMap R S (a ^ 2 - a * b * d + c * d ^ 2) := by
  simp only [map_add, map_sub, map_mul, map_pow]
  linear_combination -(algebraMap R S d) ^ 2 * relation

/-- A unit quadratic norm supplies an inverse of the original
linear element inside the same integral algebra. -/
theorem quadratic_linear_unit
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (θ : S) (b c a d : R)
    (relation : θ ^ 2 + algebraMap R S b * θ + algebraMap R S c = 0)
    (norm_unit : IsUnit (a ^ 2 - a * b * d + c * d ^ 2)) :
    IsUnit (algebraMap R S a + algebraMap R S d * θ) := by
  have unit_product :
      IsUnit ((algebraMap R S a + algebraMap R S d * θ) *
        (algebraMap R S a - algebraMap R S b * algebraMap R S d -
          algebraMap R S d * θ)) := by
    rw [quadratic_linear_product θ b c a d relation]
    exact norm_unit.map (algebraMap R S)
  exact isUnit_of_mul_isUnit_left unit_product

/-- Nonzero values on both simple residue branches make a linear
denominator a unit in the actual monogenic normalization. -/
theorem quadratic_linear_unit_of_residue_values
    {R S k : Type*} [CommRing R] [CommRing S] [Field k] [Algebra R S]
    (q : R →+* k) [IsLocalHom q]
    (θ : S) (b c a d : R)
    (relation : θ ^ 2 + algebraMap R S b * θ + algebraMap R S c = 0)
    (r₀ r₁ : k) (linear : q b = -(r₀ + r₁)) (constant : q c = r₀ * r₁)
    (first : q a + q d * r₀ ≠ 0) (second : q a + q d * r₁ ≠ 0) :
    IsUnit (algebraMap R S a + algebraMap R S d * θ) := by
  have reduced :
      q (a ^ 2 - a * b * d + c * d ^ 2) =
        (q a + q d * r₀) * (q a + q d * r₁) := by
    simp only [map_add, map_sub, map_mul, map_pow, linear, constant]
    ring
  apply quadratic_linear_unit θ b c a d relation
  apply (isUnit_map_iff q _).mp
  apply isUnit_iff_ne_zero.mpr
  rw [reduced]
  exact mul_ne_zero first second

#print axioms quadratic_linear_product
#print axioms quadratic_linear_unit
#print axioms quadratic_linear_unit_of_residue_values

end BealCM.FiveFibre.ProjectiveCorrespondence
