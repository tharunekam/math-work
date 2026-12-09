import FiveCommonOpenLocalization
import FiveCurveNormalDescent
import FiveIntegralSmoothCharts
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.DedekindDomain.Dvr

open Polynomial
open scoped BigOperators nonZeroDivisors

namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

/-- A separable characteristic-five reduction forces the actual five
branch sections to remain distinct in every injective generic field. -/
theorem branch_distinct_from_reduction {R K κ : Type*}
    [CommRing R] [Field K] [Field κ] [CharP κ 5]
    (red : R →+* κ) (f : R →+* K) (injective : Function.Injective f)
    (roots : Fin 5 → R)
    (reduced : (∏ j : Fin 5, Polynomial.X - C (roots j)).map red =
      Polynomial.X ^ 5 - Polynomial.X) :
    Function.Injective (fun j => f (roots j)) := by
  have simple : ((Polynomial.X : κ[X]) ^ 5 - Polynomial.X).Separable := by
    rw [separable_def, (reduced_derivatives (k := κ)).1]
    exact ⟨0, -1, by ring⟩
  have factor : (∏ j : Fin 5, Polynomial.X - C (red (roots j))) =
      Polynomial.X ^ 5 - Polynomial.X := by
    simpa only [map_prod, Polynomial.map_sub, map_X, map_C] using reduced
  have separable : (∏ j : Fin 5, Polynomial.X - C (red (roots j))).Separable := by
    rw [factor]
    exact simple
  intro j l equality
  exact separable.injective_of_prod_X_sub_C (congrArg red (injective equality))

/-- The split generic odd curve is Dedekind as a consequence of its
registered reduced polynomial. -/
theorem branch_dedekind_from_reduction {R K κ : Type*}
    [CommRing R] [Field K] [Field κ] [CharP κ 5]
    (red : R →+* κ) (f : R →+* K) (injective : Function.Injective f)
    (roots : Fin 5 → R)
    (reduced : (∏ j : Fin 5, Polynomial.X - C (roots j)).map red =
      Polynomial.X ^ 5 - Polynomial.X) :
    IsDedekindDomain
      (doubleCover ((∏ j : Fin 5, Polynomial.X - C (roots j)).map f)) := by
  have twoR : (2 : R) ≠ 0 := by
    intro zero
    have image : (2 : κ) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg red zero
    have divides := (CharP.cast_eq_zero_iff κ 5 2).mp image
    norm_num at divides
  have twoK : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using injective.ne twoR
  have factor : (∏ j : Fin 5, Polynomial.X - C (roots j)).map f =
      ∏ j : Fin 5, Polynomial.X - C (f (roots j)) := by
    simp only [map_prod, Polynomial.map_sub, map_X, map_C]
  rw [factor]
  exact split_odd_dedekind_over_field twoK (fun j => f (roots j))
    (branch_distinct_from_reduction red f injective roots reduced)

variable {R F : Type*} [CommRing R] [Field F]

/-- The quadratic model maps into the common open through its actual coordinates. -/
def curveOpenMap (f : R →+* F) (P : R[X]) (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X) :
    doubleCover P →+* openChart f X Y :=
  (evaluateDoubleCover f P X Y equation).codRestrict (openChart f X Y) (by
    intro z
    change (z.re.map f).eval X + (z.im.map f).eval X * Y ∈ openChart f X Y
    exact (openChart f X Y).add_mem (polynomial_mem f X Y z.re)
      ((openChart f X Y).mul_mem (polynomial_mem f X Y z.im) (ordinate_mem f X Y)))

theorem curve_open_map_injective (f : R →+* F) (P : R[X])
    [IsDomain (doubleCover P)] (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X)
    (faithful : Function.Injective (fun Q : R[X] => (Q.map f).eval X)) :
    Function.Injective (curveOpenMap f P X Y equation) := by
  intro z w equality
  apply evaluate_double_cover_injective f P X Y equation faithful
  exact congrArg (fun a : openChart f X Y => (a : F)) equality

/-- The actual coordinate map makes the generated common open an
ordinate localization of its specified quadratic model. -/
theorem curve_open_localization (f : R →+* F) (P : R[X])
    [IsDomain (doubleCover P)] (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X) (nonzero : Y ≠ 0)
    (faithful : Function.Injective (fun Q : R[X] => (Q.map f).eval X)) :
    letI : Algebra (doubleCover P) (openChart f X Y) :=
      (curveOpenMap f P X Y equation).toAlgebra
    IsLocalization.Away (ycoord P) (openChart f X Y) := by
  let : Algebra (doubleCover P) (openChart f X Y) :=
    (curveOpenMap f P X Y equation).toAlgebra
  let A := Localization.Away (ycoord P)
  obtain ⟨e, respects⟩ :=
    common_open_localization (A := A) f P X Y equation nonzero faithful
  let compatible : A ≃ₐ[doubleCover P] openChart f X Y :=
    { e with
      commutes' := by
        intro z
        apply Subtype.ext
        exact respects z }
  exact IsLocalization.isLocalization_of_algEquiv
    (Submonoid.powers (ycoord P)) compatible

/-- An actual faithful common-open model of a Dedekind quadratic curve
inherits its Dedekind structure through the ordinate localization. -/
theorem curve_open_dedekind (f : R →+* F) (P : R[X])
    [IsDedekindDomain (doubleCover P)] (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X) (nonzero : Y ≠ 0)
    (faithful : Function.Injective (fun Q : R[X] => (Q.map f).eval X)) :
    IsDedekindDomain (openChart f X Y) := by
  let : Algebra (doubleCover P) (openChart f X Y) :=
    (curveOpenMap f P X Y equation).toAlgebra
  have : IsLocalization.Away (ycoord P) (openChart f X Y) :=
    curve_open_localization f P X Y equation nonzero faithful
  have y_nonzero : ycoord P ≠ 0 := by
    intro zero
    have image : evaluateDoubleCover f P X Y equation (ycoord P) = Y := by
      simp [evaluateDoubleCover, evalPoint, doubleCoverMap, ycoord]
    rw [zero, map_zero] at image
    exact nonzero image.symm
  apply IsLocalization.isDedekindDomain (doubleCover P)
    (M := Submonoid.powers (ycoord P)) ?_ (openChart f X Y)
  rintro z ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n y_nonzero)

#print axioms branch_distinct_from_reduction
#print axioms branch_dedekind_from_reduction
#print axioms curve_open_map_injective
#print axioms curve_open_localization
#print axioms curve_open_dedekind

end
end BealCM.FiveFibre.CommonOpen
