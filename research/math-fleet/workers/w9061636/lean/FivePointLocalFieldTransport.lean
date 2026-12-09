import FivePointLocalCoordinates
import FiveProjectiveBoundaryOrders

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- The actual fixed-chart point localization carries the original
Frey function field, its original two coordinates, and the unit leading
coefficient of the correspondence quadratic. Every map is constructed
from the coefficient-preserving birational chart isomorphism. -/
theorem point_local_original_field_coordinates
    {k : Type*} [Field k] [CharZero k]
    (P Q : k[X]) [IsDomain (doubleCover P)] [IsDomain (doubleCover Q)]
    (e : FractionRing (doubleCover Q) ≃+* FractionRing (doubleCover P))
    (constants : ∀ a : k,
      e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (scalar Q a)) =
        algebraMap (doubleCover P) (FractionRing (doubleCover P)) (scalar P a))
    (exceptional shift scale ordinateScale : k)
    (scale_nonzero : scale ≠ 0) (ordinate_nonzero : ordinateScale ≠ 0)
    (u v : k) (point : v ^ 2 = Q.eval u)
    (finite : u - shift ≠ 0)
    (original_nonzero : exceptional + scale / (u - shift) ≠ 0) :
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := g.comp (scalar P)
    let U := g (xcoord P)
    let V := g (ycoord P)
    e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (xcoord Q)) =
      c shift + c scale / (U - c exceptional) →
    e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) (ycoord Q)) =
      c ordinateScale * V / (U - c exceptional) ^ 3 →
    let A := pointLocalOrder Q u v point
    ∃ red : A →+* k, IsLocalHom red ∧ Function.Surjective red ∧
      (∀ a, red (algebraMap (doubleCover Q) A a) = evalPoint Q u v point a) ∧
      ∃ inclusion : A →+* F, Function.Injective inclusion ∧
        (∀ a, inclusion (algebraMap (doubleCover Q) A a) =
          e (algebraMap (doubleCover Q) (FractionRing (doubleCover Q)) a)) ∧
        ∃ (s₀ v₀ : A) (leading : Aˣ),
          (leading : A) = 4 * s₀ ^ 2 ∧
          inclusion s₀ = U ∧ inclusion v₀ = V ∧
          red s₀ = exceptional + scale / (u - shift) ∧
          red v₀ = v * (red s₀ - exceptional) ^ 3 / ordinateScale ∧
          letI : Algebra A F := inclusion.toAlgebra
          IsFractionRing A F := by
  let F := FractionRing (doubleCover P)
  let FQ := FractionRing (doubleCover Q)
  let g := algebraMap (doubleCover P) F
  let c := g.comp (scalar P)
  let U := g (xcoord P)
  let V := g (ycoord P)
  intro abscissa ordinate
  let A := pointLocalOrder Q u v point
  let j := algebraMap (doubleCover Q) A
  let localConstants := j.comp (scalar Q)
  obtain ⟨red, localMap, surjective, evaluate⟩ :=
    point_localization_evaluation Q u v point
  letI : IsLocalHom red := localMap
  obtain ⟨localInclusion, injective, coefficients, _, localFraction⟩ :=
    point_localization_fraction_field Q u v point
  let inclusion : A →+* F := e.toRingHom.comp localInclusion
  have inclusion_injective : Function.Injective inclusion :=
    e.injective.comp injective
  have inclusion_coordinates (a : doubleCover Q) :
      inclusion (j a) = e (algebraMap (doubleCover Q) FQ a) :=
    congrArg e (coefficients a)
  have inclusion_constants (a : k) : inclusion (localConstants a) = c a := by
    change inclusion (j (scalar Q a)) = c a
    rw [inclusion_coordinates]
    exact constants a
  have imageX : inclusion (j (xcoord Q)) =
      c shift + c scale / (U - c exceptional) :=
    (inclusion_coordinates _).trans abscissa
  have imageY : inclusion (j (ycoord Q)) =
      c ordinateScale * V / (U - c exceptional) ^ 3 :=
    (inclusion_coordinates _).trans ordinate
  obtain ⟨s₀, v₀, leading, leading_value, closedS, closedV, images⟩ :=
    point_local_inverse_coordinates Q u v point red evaluate
      exceptional shift scale ordinateScale finite ordinate_nonzero original_nonzero
  have imageS : inclusion s₀ =
      c exceptional + c scale / (inclusion (j (xcoord Q)) - c shift) := by
    simpa only [inclusion_constants] using (images F inclusion).1
  have imageV : inclusion v₀ =
      inclusion (j (ycoord Q)) * (inclusion s₀ - c exceptional) ^ 3 /
        c ordinateScale := by
    simpa only [inclusion_constants] using (images F inclusion).2
  have scale_image_nonzero : c scale ≠ 0 := by
    simpa only [_root_.map_zero] using c.injective.ne scale_nonzero
  have ordinate_image_nonzero : c ordinateScale ≠ 0 := by
    simpa only [_root_.map_zero] using c.injective.ne ordinate_nonzero
  obtain ⟨originalS, originalV⟩ := fixed_chart_inverse_coordinates
    U V (c exceptional) (c shift) (c scale) (c ordinateScale)
    (inclusion (j (xcoord Q))) (inclusion (j (ycoord Q)))
    (embedded_coordinate_differences_nonzero P g
      (IsFractionRing.injective (doubleCover P) F) exceptional 0).1
    scale_image_nonzero ordinate_image_nonzero imageX imageY
  have oldS : inclusion s₀ = U := imageS.trans originalS
  have oldV : inclusion v₀ = V := by
    rw [imageV, imageS]
    exact originalV
  letI : Algebra A FQ := localInclusion.toAlgebra
  letI : IsFractionRing A FQ := localFraction
  letI : Algebra A F := inclusion.toAlgebra
  let algebraEquivalence : FQ ≃ₐ[A] F :=
    { e with commutes' := fun _ => rfl }
  have fraction : IsFractionRing A F :=
    IsFractionRing.of_algEquiv algebraEquivalence
  exact ⟨red, localMap, surjective, evaluate, inclusion, inclusion_injective,
    inclusion_coordinates, s₀, v₀, leading, leading_value, oldS, oldV,
    closedS, closedV, fraction⟩

#print axioms point_local_original_field_coordinates

end
end BealCM.FiveFibre.ProjectiveCorrespondence
