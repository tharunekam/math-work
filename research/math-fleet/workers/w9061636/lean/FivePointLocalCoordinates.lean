import FivePointLocalOrder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- The inverse fixed-chart coordinates are actual elements of the
local ring at the given point. Their nonzero original abscissa makes
the Frey quadratic leading coefficient a unit in this same ring. -/
theorem point_local_inverse_coordinates
    {k : Type*} [Field k] [CharZero k]
    (P : k[X]) (u v : k) (point : v ^ 2 = P.eval u)
    (red : pointLocalOrder P u v point →+* k) [IsLocalHom red]
    (evaluate : ∀ a, red (algebraMap (doubleCover P) (pointLocalOrder P u v point) a) =
      evalPoint P u v point a)
    (exceptional shift scale ordinateScale : k)
    (finite : u - shift ≠ 0) (ordinate_nonzero : ordinateScale ≠ 0)
    (original_nonzero : exceptional + scale / (u - shift) ≠ 0) :
    let A := pointLocalOrder P u v point
    let j := algebraMap (doubleCover P) A
    let constants := j.comp (scalar P)
    ∃ (s₀ v₀ : A) (leading : Aˣ),
      (leading : A) = 4 * s₀ ^ 2 ∧
      red s₀ = exceptional + scale / (u - shift) ∧
      red v₀ = v * (red s₀ - exceptional) ^ 3 / ordinateScale ∧
      ∀ (F : Type*) [Field F] (inclusion : A →+* F),
        inclusion s₀ = inclusion (constants exceptional) +
          inclusion (constants scale) /
            (inclusion (j (xcoord P)) - inclusion (constants shift)) ∧
        inclusion v₀ = inclusion (j (ycoord P)) *
          (inclusion s₀ - inclusion (constants exceptional)) ^ 3 /
            inclusion (constants ordinateScale) := by
  let A := pointLocalOrder P u v point
  let j := algebraMap (doubleCover P) A
  let constants := j.comp (scalar P)
  have closedConstant (a : k) : red (constants a) = a := by
    change red (j (scalar P a)) = a
    rw [evaluate]
    simp [evalPoint, scalar]
  have closedX : red (j (xcoord P)) = u := by
    rw [evaluate]
    simp [evalPoint, xcoord]
  have closedY : red (j (ycoord P)) = v := by
    rw [evaluate]
    simp [evalPoint, ycoord]
  have gapUnit : IsUnit (j (xcoord P) - constants shift) := by
    apply (isUnit_map_iff red _).mp
    apply isUnit_iff_ne_zero.mpr
    rw [map_sub, closedX, closedConstant]
    exact finite
  obtain ⟨gap, gapValue⟩ := gapUnit
  have ordinateUnit : IsUnit (constants ordinateScale) :=
    (isUnit_iff_ne_zero.mpr ordinate_nonzero).map constants
  obtain ⟨ordinate, ordinateValue⟩ := ordinateUnit
  let s₀ := constants exceptional + constants scale * (↑gap⁻¹ : A)
  let v₀ := j (ycoord P) * (s₀ - constants exceptional) ^ 3 * (↑ordinate⁻¹ : A)
  have inverseImage {F : Type*} [Field F] (h : A →+* F) (unit : Aˣ) :
      h (↑unit⁻¹ : A) = (h (unit : A))⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff ((unit.isUnit.map h).ne_zero)).mpr
    rw [← map_mul, Units.inv_mul, map_one]
  have images {F : Type*} [Field F] (h : A →+* F) :
      h s₀ = h (constants exceptional) + h (constants scale) /
        (h (j (xcoord P)) - h (constants shift)) ∧
      h v₀ = h (j (ycoord P)) * (h s₀ - h (constants exceptional)) ^ 3 /
        h (constants ordinateScale) := by
    constructor
    · dsimp only [s₀]
      rw [map_add, map_mul, inverseImage, gapValue, map_sub, div_eq_mul_inv]
    · dsimp only [v₀]
      rw [map_mul, map_mul, map_pow, map_sub, inverseImage,
        ordinateValue, div_eq_mul_inv]
  obtain ⟨closedS, closedV⟩ := images red
  have original : red s₀ = exceptional + scale / (u - shift) := by
    simpa only [closedConstant, closedX] using closedS
  have ordinateClosed : red v₀ = v * (red s₀ - exceptional) ^ 3 / ordinateScale := by
    simpa only [closedConstant, closedY] using closedV
  have leadingUnit : IsUnit (4 * s₀ ^ 2) := by
    apply (isUnit_map_iff red _).mp
    apply isUnit_iff_ne_zero.mpr
    rw [map_mul, map_pow, map_ofNat, original]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 original_nonzero)
  obtain ⟨leading, leadingValue⟩ := leadingUnit
  exact ⟨s₀, v₀, leading, leadingValue, original, ordinateClosed,
    fun _ _ inclusion => images inclusion⟩

/-- The constructed inverse coordinates recover the original
function-field coordinates from the exact fixed-chart formulas. -/
theorem fixed_chart_inverse_coordinates
    {F : Type*} [Field F] (U V exceptional shift scale ordinateScale X Y : F)
    (finite : U - exceptional ≠ 0) (scale_nonzero : scale ≠ 0)
    (ordinate_nonzero : ordinateScale ≠ 0)
    (abscissa : X = shift + scale / (U - exceptional))
    (ordinate : Y = ordinateScale * V / (U - exceptional) ^ 3) :
    exceptional + scale / (X - shift) = U ∧
      Y * (exceptional + scale / (X - shift) - exceptional) ^ 3 / ordinateScale = V := by
  have difference : X - shift = scale / (U - exceptional) := by
    rw [abscissa]
    ring
  have recovered : exceptional + scale / (X - shift) = U := by
    rw [difference]
    field_simp [finite, scale_nonzero]
    ring
  refine ⟨recovered, ?_⟩
  rw [recovered, ordinate]
  field_simp [finite, ordinate_nonzero]

#print axioms point_local_inverse_coordinates
#print axioms fixed_chart_inverse_coordinates

end
end BealCM.FiveFibre.ProjectiveCorrespondence
