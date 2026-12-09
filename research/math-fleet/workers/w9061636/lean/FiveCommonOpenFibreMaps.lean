import FiveGenericCommonOpenAction
import FiveGenericCommonOpenDedekind
import FiveLocalizedPointTransport

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.CommonOpen
noncomputable section
open IntegralTower GeometricOdd

theorem curve_open_map_coordinates {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (P : R[X]) (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X) :
    (∀ r, curveOpenMap f P X Y equation (scalar P r) = coefficientMap f X Y r) ∧
    curveOpenMap f P X Y equation (xcoord P) = abscissa f X Y ∧
    curveOpenMap f P X Y equation (ycoord P) = ⟨Y, ordinate_mem f X Y⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    apply Subtype.ext
    simp [curveOpenMap, evaluateDoubleCover, evalPoint, doubleCoverMap,
      scalar, coefficientMap]
  · apply Subtype.ext
    simp [curveOpenMap, evaluateDoubleCover, evalPoint, doubleCoverMap,
      xcoord, abscissa]
  · apply Subtype.ext
    simp [curveOpenMap, evaluateDoubleCover, evalPoint, doubleCoverMap, ycoord]

/-- The actual affine coefficient-change map commutes with inclusion
from the integral ordinate open into its generic ordinate open. -/
theorem curve_open_map_basechange {R K F : Type*}
    [CommRing R] [Field K] [Field F]
    (j : R →+* K) (c : K →+* F) (P : R[X]) (X Y : F)
    (equation : Y ^ 2 = (P.map (c.comp j)).eval X) :
    (coefficientInclusion j c X Y).comp (curveOpenMap (c.comp j) P X Y equation) =
      (curveOpenMap c (P.map j) X Y
        (by simpa only [Polynomial.map_map] using equation)).comp
          (doubleCoverMap j P (P.map j) rfl) := by
  apply RingHom.ext
  intro z
  apply Subtype.ext
  change (z.re.map (c.comp j)).eval X + (z.im.map (c.comp j)).eval X * Y =
    ((z.re.map j).map c).eval X + ((z.im.map j).map c).eval X * Y
  simp only [Polynomial.map_map]

/-- A genuine coefficient and coordinate reduction square on the open
rings restricts to the actual affine quadratic base-change square. -/
theorem curve_open_map_reduction {R k F G : Type*}
    [CommRing R] [CommRing k] [Field F] [Field G]
    (red : R →+* k) (f : R →+* F) (g : k →+* G)
    (P : R[X]) (Q : k[X]) (polynomial : P.map red = Q)
    (X Y : F) (U V : G)
    (equation : Y ^ 2 = (P.map f).eval X)
    (reduced_equation : V ^ 2 = (Q.map g).eval U)
    (q : openChart f X Y →+* openChart g U V)
    (coefficients : ∀ r, q (coefficientMap f X Y r) = coefficientMap g U V (red r))
    (abscissa_reduction : q (abscissa f X Y) = abscissa g U V)
    (ordinate_reduction : q ⟨Y, ordinate_mem f X Y⟩ = ⟨V, ordinate_mem g U V⟩) :
    q.comp (curveOpenMap f P X Y equation) =
      (curveOpenMap g Q U V reduced_equation).comp (doubleCoverMap red P Q polynomial) := by
  have source := curve_open_map_coordinates f P X Y equation
  have target := curve_open_map_coordinates g Q U V reduced_equation
  have mapped_constant (r : R) :
      doubleCoverMap red P Q polynomial (scalar P r) = scalar Q (red r) := by
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, scalar]
  have mapped_x : doubleCoverMap red P Q polynomial (xcoord P) = xcoord Q := by
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, xcoord]
  have mapped_y : doubleCoverMap red P Q polynomial (ycoord P) = ycoord Q := by
    apply QuadraticAlgebra.ext <;> simp [doubleCoverMap, ycoord]
  apply double_cover_hom_ext P
  · intro r
    simp only [RingHom.comp_apply, source.1, mapped_constant, target.1]
    exact coefficients r
  · simp only [RingHom.comp_apply, source.2.1, mapped_x, target.2.1]
    exact abscissa_reduction
  · simp only [RingHom.comp_apply, source.2.2, mapped_y, target.2.2]
    exact ordinate_reduction

/-- The semilinear coefficient action on the actual function field gives
the coefficient action of its actual integral common-open restriction. -/
theorem curve_open_semilinear_coefficients {R F : Type*}
    [CommRing R] [Field F]
    (f : R →+* F) (P : R[X]) (X Y : F)
    (equation : Y ^ 2 = (P.map f).eval X)
    (σ : R ≃+* R) (Φ : F ≃+* F)
    (coefficients : ∀ r, Φ (f r) = f (σ r))
    (χ : openChart f X Y ≃+* openChart f X Y)
    (restriction : ∀ s, ((χ s : openChart f X Y) : F) = Φ s) :
    ∀ r, χ (curveOpenMap f P X Y equation (scalar P r)) =
      curveOpenMap f P X Y equation (scalar P (σ r)) := by
  intro r
  rw [(curve_open_map_coordinates f P X Y equation).1 r,
    (curve_open_map_coordinates f P X Y equation).1 (σ r)]
  apply Subtype.ext
  change ((χ (coefficientMap f X Y r) : openChart f X Y) : F) = f (σ r)
  rw [restriction]
  exact coefficients r

/-- Actual field and integral-open actions transport finite good
horizontal divisors on the registered kind of quadratic model. -/
theorem common_open_point_product_transport {R F ι : Type*}
    [CommRing R] [Field F] [Fintype ι]
    (f : R →+* F) (P : R[X]) [IsDomain (doubleCover P)]
    (X Y : F) (equation : Y ^ 2 = (P.map f).eval X) (nonzero : Y ≠ 0)
    (faithful : Function.Injective (fun H : R[X] => (H.map f).eval X))
    (σ : R ≃+* R) (Φ : F ≃+* F)
    (coefficients : ∀ r, Φ (f r) = f (σ r))
    (χ : openChart f X Y ≃+* openChart f X Y)
    (restriction : ∀ s, ((χ s : openChart f X Y) : F) = Φ s)
    (u v : ι → R) (points : ∀ j, (v j) ^ 2 = P.eval (u j))
    (units : ∀ j, IsUnit (v j)) :
    ∃ u' v' : ι → R, (∀ j, (v' j) ^ 2 = P.eval (u' j)) ∧
      (∀ j, IsUnit (v' j)) ∧
      ((∏ j, pointIdeal P (u j) (v j)).map (curveOpenMap f P X Y equation)).map
        χ.toRingHom =
      (∏ j, pointIdeal P (u' j) (v' j)).map (curveOpenMap f P X Y equation) := by
  let : Algebra (doubleCover P) (openChart f X Y) :=
    (curveOpenMap f P X Y equation).toAlgebra
  have : IsLocalization.Away (ycoord P) (openChart f X Y) :=
    curve_open_localization f P X Y equation nonzero faithful
  exact localized_point_product_transport P σ χ
    (curve_open_semilinear_coefficients f P X Y equation σ Φ coefficients χ restriction)
    u v points units

#print axioms curve_open_map_coordinates
#print axioms curve_open_map_basechange
#print axioms curve_open_map_reduction
#print axioms curve_open_semilinear_coefficients
#print axioms common_open_point_product_transport

end
end BealCM.FiveFibre.CommonOpen
