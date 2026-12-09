import FiveRealCorrespondenceScaled
import Mathlib.RingTheory.LocalRing.RingHom.Basic

namespace BealCM.RealCorrespondence

section Integral
variable {R : Type*} [CommRing R]

/-- The primitive correspondence equation over the exceptional Frey root. -/
def exceptionalCorrespondence (k rho e fiveFactor u z : R) : R :=
  4 * u ^ 36 * fiveFactor ^ 5 * k ^ 3 * e ^ 2 * z ^ 2 +
    ((u ^ 4 * rho - 3) * u ^ 60 * fiveFactor ^ 8 * k ^ 5 * e ^ 3 +
      rho + u ^ 4 * fiveFactor) * z +
    (u ^ 4 * rho - 1) * u ^ 84 * fiveFactor ^ 11 * k ^ 7 * e ^ 4 +
    (3 * rho + u ^ 4 * fiveFactor) * u ^ 24 * fiveFactor ^ 3 * k ^ 2 * e

theorem exceptional_correspondence_factor
    (k rho e fiveFactor u z : R) (five : (5 : R) = u ^ 8 * fiveFactor) :
    correspondence (5 * k) (u ^ 4 * rho) (125 * k ^ 2 * e) 0 z =
      u ^ 12 * fiveFactor * k * exceptionalCorrespondence k rho e fiveFactor u z := by
  have center : 125 * k ^ 2 * e = u ^ 24 * fiveFactor ^ 3 * k ^ 2 * e := by
    calc
      125 * k ^ 2 * e = (5 : R) ^ 3 * k ^ 2 * e := by ring
      _ = _ := by rw [five]; ring
  rw [center]
  dsimp [correspondence, exceptionalCorrespondence]
  rw [five]
  ring

end Integral

section Residue
variable {R κ : Type*} [CommRing R] [Field κ]

/-- The exact small-root equation supplies its full factor 125*k²,
including when k has positive valuation. -/
theorem exceptional_root_factor
    (red : R →+* κ) [IsLocalHom red] (k a s : R)
    (small : red s = 0) (parameter : red a ≠ 0)
    (root : s ^ 6 + 50 * k * s ^ 3 - a * s + 125 * k ^ 2 = 0) :
    ∃ e : Rˣ, s = 125 * k ^ 2 * (e : R) := by
  let denominator := a - s ^ 5 - 50 * k * s ^ 2
  have unit : IsUnit denominator := by
    apply (isUnit_map_iff red _).mp
    apply isUnit_iff_ne_zero.mpr
    simpa [denominator, small] using parameter
  obtain ⟨denominatorUnit, value⟩ := unit
  have equation : s * denominator = 125 * k ^ 2 := by
    dsimp [denominator]
    linear_combination -root
  refine ⟨denominatorUnit⁻¹, ?_⟩
  calc
    s = (s * denominator) * (↑denominatorUnit⁻¹ : R) := by
      rw [← value, mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [equation]

theorem exceptional_correspondence_residue
    (red : R →+* κ) (k rho e fiveFactor u z : R)
    (uniformizer : red u = 0) (real_root : red rho = 2) :
    red (exceptionalCorrespondence k rho e fiveFactor u z) = 2 * red z := by
  simp [exceptionalCorrespondence, uniformizer, real_root]

end Residue

section Domain
variable {R κ : Type*} [CommRing R] [IsDomain R] [Field κ] [CharP κ 5]

/-- Every integral second abscissa above the exceptional point reduces
to zero in the original sextic coordinate. -/
theorem exceptional_integral_abscissa_residue
    (red : R →+* κ) (k rho e fiveFactor u z : R)
    (five : (5 : R) = u ^ 8 * fiveFactor)
    (uniformizer_nonzero : u ≠ 0) (five_factor_nonzero : fiveFactor ≠ 0)
    (parameter_nonzero : k ≠ 0)
    (uniformizer : red u = 0) (real_root : red rho = 2)
    (relation : correspondence (5 * k) (u ^ 4 * rho) (125 * k ^ 2 * e) 0 z = 0) :
    red z = 0 := by
  rw [exceptional_correspondence_factor k rho e fiveFactor u z five] at relation
  have normalized : exceptionalCorrespondence k rho e fiveFactor u z = 0 :=
    (mul_eq_zero.mp relation).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 12 uniformizer_nonzero)
        five_factor_nonzero) parameter_nonzero)
  have reduced : 2 * red z = 0 := by
    rw [← exceptional_correspondence_residue red k rho e fiveFactor u z uniformizer real_root,
      normalized, map_zero]
  have two : (2 : κ) ≠ 0 := by
    intro zero
    exact (by norm_num : ¬ (5 : ℕ) ∣ 2) ((CharP.cast_eq_zero_iff κ 5 2).mp zero)
  exact (mul_eq_zero.mp reduced).resolve_left two

end Domain

#print axioms exceptional_correspondence_factor
#print axioms exceptional_root_factor
#print axioms exceptional_correspondence_residue
#print axioms exceptional_integral_abscissa_residue

end BealCM.RealCorrespondence
