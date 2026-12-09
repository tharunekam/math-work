import FiveCommonOpenAction
import FiveDoubleCoverEmbedding
import Mathlib.RingTheory.Localization.Away.Basic

open Polynomial
namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

/-- Every polynomial in the actual abscissa has coefficients in the
explicit common-open subring. -/
theorem polynomial_mem {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (X Y : F) (P : R[X]) :
    (P.map f).eval X ∈ openChart f X Y := by
  apply Polynomial.induction_on' P
  · intro Q U hQ hU
    simpa only [Polynomial.map_add, eval_add] using
      (openChart f X Y).add_mem hQ hU
  · intro n a
    simpa only [Polynomial.map_monomial, eval_monomial] using
      (openChart f X Y).mul_mem (constant_mem f X Y a)
        ((openChart f X Y).pow_mem (abscissa_mem f X Y) n)

/-- The generated common open is precisely the ordinate localization of
the quadratic model. The equivalence respects the original coordinate
algebra, so ideal extension and reduction can use this actual ring. -/
theorem common_open_localization {R F A : Type*}
    [CommRing R] [Field F] [CommRing A]
    (f : R →+* F) (P : R[X]) [IsDomain (doubleCover P)]
    (X Y : F) (equation : Y ^ 2 = (P.map f).eval X) (nonzero : Y ≠ 0)
    (polynomial_injective : Function.Injective (fun Q : R[X] => (Q.map f).eval X))
    [Algebra (doubleCover P) A] [IsLocalization.Away (ycoord P) A] :
    ∃ e : A ≃+* openChart f X Y, ∀ z : doubleCover P,
      ((e (algebraMap (doubleCover P) A z) : openChart f X Y) : F) =
        evaluateDoubleCover f P X Y equation z := by
  let B := doubleCover P
  let S := openChart f X Y
  let g := evaluateDoubleCover f P X Y equation
  have gx : g (xcoord P) = X := by
    simp [g, evaluateDoubleCover, evalPoint, doubleCoverMap, xcoord]
  have gy : g (ycoord P) = Y := by
    simp [g, evaluateDoubleCover, evalPoint, doubleCoverMap, ycoord]
  have gc (r : R) : g (scalar P r) = f r := by
    simp [g, evaluateDoubleCover, evalPoint, doubleCoverMap, scalar]
  have gmem (z : B) : g z ∈ S := by
    change (z.re.map f).eval X + (z.im.map f).eval X * Y ∈ S
    exact S.add_mem (polynomial_mem f X Y z.re)
      (S.mul_mem (polynomial_mem f X Y z.im) (ordinate_mem f X Y))
  have unit : IsUnit (g (ycoord P)) := by
    rw [gy]
    exact isUnit_iff_ne_zero.mpr nonzero
  let h : A →+* F := IsLocalization.Away.lift (ycoord P) unit
  have on_base (z : B) : h (algebraMap B A z) = g z :=
    IsLocalization.Away.lift_eq (ycoord P) unit z
  have ginj : Function.Injective g :=
    evaluate_double_cover_injective f P X Y equation polynomial_injective
  have hinj : Function.Injective h := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq
      (Submonoid.powers (ycoord P)) h).mpr
    intro z w
    constructor
    · exact congrArg h
    · intro eq
      apply congrArg (algebraMap B A)
      apply ginj
      simpa only [on_base] using eq
  have hmem (z : A) : h z ∈ S := by
    obtain ⟨n, a, relation⟩ := IsLocalization.Away.surj (ycoord P) z
    have evaluated : h z * Y ^ n = g a := by
      simpa only [map_mul, map_pow, on_base, gy] using congrArg h relation
    have fraction : h z = g a * (Y⁻¹) ^ n := by
      apply mul_right_cancel₀ (pow_ne_zero n nonzero)
      calc
        h z * Y ^ n = g a := evaluated
        _ = (g a * (Y⁻¹) ^ n) * Y ^ n := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ nonzero, one_pow, mul_one]
    rw [fraction]
    exact S.mul_mem (gmem a) (S.pow_mem (inverse_ordinate_mem f X Y) n)
  let q : A := IsLocalization.Away.invSelf (ycoord P)
  have inverse : h q = Y⁻¹ := by
    apply mul_left_cancel₀ nonzero
    calc
      Y * h q = h (algebraMap B A (ycoord P) * q) := by
        rw [map_mul, on_base, gy]
      _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
      _ = Y * Y⁻¹ := (mul_inv_cancel₀ nonzero).symm
  have generated : S ≤ h.range := by
    apply Subring.closure_le.mpr
    intro z hz
    rcases hz with constants | coordinates
    · obtain ⟨r, rfl⟩ := constants
      exact ⟨algebraMap B A (scalar P r), (on_base _).trans (gc r)⟩
    · have coordinate_cases : z = X ∨ z = Y ∨ z = Y⁻¹ := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using coordinates
      rcases coordinate_cases with rfl | rfl | rfl
      · exact ⟨algebraMap B A (xcoord P), (on_base _).trans gx⟩
      · exact ⟨algebraMap B A (ycoord P), (on_base _).trans gy⟩
      · exact ⟨q, inverse⟩
  let c : A →+* S := h.codRestrict S hmem
  have cinj : Function.Injective c := by
    intro z w eq
    exact hinj (congrArg (fun a : S => (a : F)) eq)
  have csurj : Function.Surjective c := by
    intro z
    obtain ⟨a, ha⟩ := generated z.property
    exact ⟨a, Subtype.ext ha⟩
  exact ⟨RingEquiv.ofBijective c ⟨cinj, csurj⟩, on_base⟩

#print axioms polynomial_mem
#print axioms common_open_localization
end
end BealCM.FiveFibre.CommonOpen
