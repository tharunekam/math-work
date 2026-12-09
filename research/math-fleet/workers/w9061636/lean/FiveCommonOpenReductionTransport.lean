import FiveCommonOpenLocalization
import FiveCommonOpenReduction

open Polynomial
namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

/-- Every coefficient homomorphism induces a genuine map of the two
generated common-open rings. The map agrees on every coordinate and
is surjective whenever the coefficient map is surjective. -/
theorem common_open_coefficient_map {R k F L : Type*}
    [CommRing R] [Field k] [Field F] [Field L]
    (red : R →+* k)
    (P : R[X]) (Q : k[X]) (reduced : P.map red = Q)
    [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)]
    (f : R →+* F) (c : k →+* L) (X Y : F) (x y : L)
    (generic_equation : Y ^ 2 = (P.map f).eval X) (generic_nonzero : Y ≠ 0)
    (generic_faithful : Function.Injective (fun U : R[X] => (U.map f).eval X))
    (closed_equation : y ^ 2 = (Q.map c).eval x) (closed_nonzero : y ≠ 0)
    (closed_faithful : Function.Injective (fun U : k[X] => (U.map c).eval x)) :
    ∃ q : openChart f X Y →+* openChart c x y,
      (Function.Surjective red → Function.Surjective q) ∧
      (∀ r, q (coefficientMap f X Y r) = coefficientMap c x y (red r)) ∧
      q (abscissa f X Y) = abscissa c x y ∧
      q ⟨Y, ordinate_mem f X Y⟩ = ⟨y, ordinate_mem c x y⟩ := by
  let A := Localization.Away (ycoord P)
  let B := Localization.Away (ycoord Q)
  let a := algebraMap (doubleCover P) A
  let b := algebraMap (doubleCover Q) B
  obtain ⟨e, generic_base⟩ := common_open_localization (A := A)
    f P X Y generic_equation generic_nonzero generic_faithful
  obtain ⟨e₀, closed_base⟩ := common_open_localization (A := B)
    c Q x y closed_equation closed_nonzero closed_faithful
  have generic_coefficients (r : R) :
      e (a (scalar P r)) = coefficientMap f X Y r := by
    apply Subtype.ext
    rw [generic_base]
    simp [evaluateDoubleCover, doubleCoverMap, evalPoint, scalar, coefficientMap]
  have generic_x : e (a (xcoord P)) = abscissa f X Y := by
    apply Subtype.ext
    rw [generic_base]
    simp [evaluateDoubleCover, doubleCoverMap, evalPoint, xcoord, abscissa]
  have generic_y : e (a (ycoord P)) = ⟨Y, ordinate_mem f X Y⟩ := by
    apply Subtype.ext
    rw [generic_base]
    simp [evaluateDoubleCover, doubleCoverMap, evalPoint, ycoord]
  have closed_coefficients (r : k) :
      e₀ (b (scalar Q r)) = coefficientMap c x y r := by
    apply Subtype.ext
    rw [closed_base]
    simp [evaluateDoubleCover, doubleCoverMap, evalPoint, scalar, coefficientMap]
  have closed_x : e₀ (b (xcoord Q)) = abscissa c x y := by
    apply Subtype.ext
    rw [closed_base]
    simp [evaluateDoubleCover, doubleCoverMap, evalPoint, xcoord, abscissa]
  have closed_y : e₀ (b (ycoord Q)) = ⟨y, ordinate_mem c x y⟩ := by
    apply Subtype.ext
    rw [closed_base]
    simp [evaluateDoubleCover, doubleCoverMap, evalPoint, ycoord]
  let q₀ : A →+* B := localizationReduction red P Q reduced
  let q := e₀.toRingHom.comp (q₀.comp e.symm.toRingHom)
  have on_base (z : doubleCover P) :
      q (e (a z)) = e₀ (b (doubleCoverMap red P Q reduced z)) := by
    change e₀ (q₀ (e.symm (e (a z)))) = _
    rw [e.symm_apply_apply]
    exact congrArg e₀ (localization_reduction_base red P Q reduced z)
  have onto (surjective : Function.Surjective red) : Function.Surjective q :=
    e₀.surjective.comp
      ((localization_reduction_surjective red surjective P Q reduced).comp e.symm.surjective)
  refine ⟨q, onto, ?_, ?_, ?_⟩
  · intro r
    rw [← generic_coefficients, on_base]
    simpa [doubleCoverMap, scalar] using closed_coefficients (red r)
  · rw [← generic_x, on_base]
    simpa [doubleCoverMap, xcoord] using closed_x
  · rw [← generic_y, on_base]
    simpa [doubleCoverMap, ycoord] using closed_y

/-- Coefficient reduction induces a genuine surjective map of the two
generated common-open rings. It is constructed through their actual
ordinate localizations and agrees with reduction on every generator. -/
theorem common_open_reduction {R k F L : Type*}
    [CommRing R] [Field k] [Field F] [Field L]
    (red : R →+* k) (surjective : Function.Surjective red)
    (P : R[X]) (Q : k[X]) (reduced : P.map red = Q)
    [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)]
    (f : R →+* F) (c : k →+* L) (X Y : F) (x y : L)
    (generic_equation : Y ^ 2 = (P.map f).eval X) (generic_nonzero : Y ≠ 0)
    (generic_faithful : Function.Injective (fun U : R[X] => (U.map f).eval X))
    (closed_equation : y ^ 2 = (Q.map c).eval x) (closed_nonzero : y ≠ 0)
    (closed_faithful : Function.Injective (fun U : k[X] => (U.map c).eval x)) :
    ∃ q : openChart f X Y →+* openChart c x y,
      Function.Surjective q ∧
      (∀ r, q (coefficientMap f X Y r) = coefficientMap c x y (red r)) ∧
      q (abscissa f X Y) = abscissa c x y ∧
      q ⟨Y, ordinate_mem f X Y⟩ = ⟨y, ordinate_mem c x y⟩ := by
  obtain ⟨q, onto, coefficients, x_coordinate, y_coordinate⟩ :=
    common_open_coefficient_map red P Q reduced f c X Y x y
      generic_equation generic_nonzero generic_faithful
      closed_equation closed_nonzero closed_faithful
  exact ⟨q, onto surjective, coefficients, x_coordinate, y_coordinate⟩

#print axioms common_open_coefficient_map
#print axioms common_open_reduction
end
end BealCM.FiveFibre.CommonOpen
