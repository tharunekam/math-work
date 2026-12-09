import FiveGeometricOpenExtension
import FiveClosedModelClassMap
import Mathlib.RingTheory.Algebraic.Integral

open Polynomial
namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

/-- The faithful abscissa stays transcendental after an algebraic
coefficient extension and a compatible actual function-field embedding. -/
theorem transcendental_geometric_extension
    {E K F G : Type*} [Field E] [Field K] [Field F] [Field G]
    [Algebra E K] [Algebra.IsAlgebraic E K]
    [Algebra E F] [Algebra K G] [Algebra E G] [IsScalarTower E K G]
    (ψ : F →ₐ[E] G) (X : F) (transcendental : Transcendental E X) :
    Transcendental K (ψ X) := by
  have embedded : Transcendental E (ψ X) := by
    intro algebraic
    exact transcendental ((isAlgebraic_algHom_iff ψ ψ.injective).mp algebraic)
  exact embedded.extendScalars K

/-- The quadratic equation itself transports through the actual
coefficient and function-field embedding square. -/
theorem curve_equation_geometric_extension
    {R K F G : Type*} [CommRing R] [Field K] [Field F] [Field G]
    (ψ : F →+* G) (f : R →+* F) (j : R →+* K) (c : K →+* G)
    (coefficient_square : ψ.comp f = c.comp j)
    (P : R[X]) (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X) :
    (ψ Y) ^ 2 = ((P.map j).map c).eval (ψ X) := by
  have mapped := congrArg ψ equation
  simpa only [map_pow, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    Polynomial.map_map, coefficient_square] using mapped

/-- The concrete reduced-model inclusion is its actual coordinate
evaluation into the already constructed closed common open. -/
theorem closed_model_map_eq_curve_open
    {k : Type*} [Field k] (P : k[X]) (model : P = X ^ 5 - X)
    (equation :
      closedY k ^ 2 = (P.map (closedConstants k)).eval (closedX k)) :
    closedModelMap P model =
      curveOpenMap (closedConstants k) P (closedX k) (closedY k) equation := by
  apply double_cover_hom_ext P
  · intro a
    apply Subtype.ext
    simp [closedModelMap, closedCurveMap, curveOpenMap, evaluateDoubleCover,
      evalPoint, doubleCoverMap, scalar, closedConstants, constantMap]
  · apply Subtype.ext
    simp [closedModelMap, closedCurveMap, curveOpenMap, evaluateDoubleCover,
      evalPoint, doubleCoverMap, xcoord, closedX, fibreX]
  · apply Subtype.ext
    simp [closedModelMap, closedCurveMap, curveOpenMap, evaluateDoubleCover,
      evalPoint, doubleCoverMap, ycoord, closedY, fibreY]

/-- The registered coefficient and coordinate reduction data gives
exactly the closed affine square used by geometric torsion specialization. -/
theorem curve_open_map_closed_reduction
    {R k F : Type*} [CommRing R] [Field k] [Field F]
    (red : R →+* k) (f : R →+* F) (P : R[X])
    (model : P.map red = X ^ 5 - X)
    (X Y : F) (equation : Y ^ 2 = (P.map f).eval X)
    (q : openChart f X Y →+* closedOpen k)
    (coefficients : ∀ r, q (coefficientMap f X Y r) =
      coefficientMap (closedConstants k) (closedX k) (closedY k) (red r))
    (abscissa_reduction : q (abscissa f X Y) =
      abscissa (closedConstants k) (closedX k) (closedY k))
    (ordinate_reduction : q ⟨Y, ordinate_mem f X Y⟩ =
      ⟨closedY k, ordinate_mem (closedConstants k) (closedX k) (closedY k)⟩) :
    q.comp (curveOpenMap f P X Y equation) =
      (closedModelMap (P.map red) model).comp
        (doubleCoverMap red P (P.map red) rfl) := by
  have reduced_equation :
      closedY k ^ 2 = ((P.map red).map (closedConstants k)).eval (closedX k) := by
    rw [model]
    simpa using CommonOpen.closed_equation k
  have square := curve_open_map_reduction red f (closedConstants k)
    P (P.map red) rfl X Y (closedX k) (closedY k) equation reduced_equation
      q coefficients abscissa_reduction ordinate_reduction
  rw [← closed_model_map_eq_curve_open (P.map red) model reduced_equation] at square
  exact square

#print axioms transcendental_geometric_extension
#print axioms curve_equation_geometric_extension
#print axioms closed_model_map_eq_curve_open
#print axioms curve_open_map_closed_reduction

end
end BealCM.FiveFibre.CommonOpen
