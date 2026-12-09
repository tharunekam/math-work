import FiveFunctionFieldGenerators
import FiveCommonOpenUnits
import Mathlib.Algebra.Ring.Subring.Basic

open Polynomial

namespace BealCM.RealCorrespondence

open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

theorem curve_coordinate_image_mem
    {K F : Type*} [CommRing K] [CommRing F]
    (P : K[X]) (j : doubleCover P →+* F) (S : Subring F)
    (coefficients : ∀ a : K, j (scalar P a) ∈ S)
    (abscissa : j (xcoord P) ∈ S) (ordinate : j (ycoord P) ∈ S) :
    ∀ z : doubleCover P, j z ∈ S := by
  have polynomial (Q : K[X]) :
      j (algebraMap K[X] (doubleCover P) Q) ∈ S := by
    refine Polynomial.induction_on' Q ?_ ?_
    · intro U V hU hV
      simpa only [map_add] using S.add_mem hU hV
    · intro n a
      have monomial :
          algebraMap K[X] (doubleCover P) (Polynomial.monomial n a) =
            scalar P a * xcoord P ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [monomial, map_mul, map_pow]
      exact S.mul_mem (coefficients a) (S.pow_mem abscissa n)
  intro z
  have decomposition : z =
      algebraMap K[X] (doubleCover P) z.re +
        algebraMap K[X] (doubleCover P) z.im * ycoord P := by
    apply QuadraticAlgebra.ext <;>
      simp [ycoord, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  rw [decomposition, map_add, map_mul]
  exact S.add_mem (polynomial z.re) (S.mul_mem (polynomial z.im) ordinate)

/-- Two-sided stability of the actual image ring transports a
field action to the original coordinate ring. -/
theorem ring_action_of_range_stability
    {R F : Type*} [CommRing R] [CommRing F]
    (j : R →+* F) (injective : Function.Injective j) (Phi : F ≃+* F)
    (forward : ∀ z ∈ j.range, Phi z ∈ j.range)
    (backward : ∀ z ∈ j.range, Phi.symm z ∈ j.range) :
    ∃ alpha : R ≃+* R, ∀ z, j (alpha z) = Phi (j z) := by
  let S := j.range
  let e : R ≃+* S := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun x y h => injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let beta : S ≃+* S :=
    { toFun := fun z => ⟨Phi z, forward z z.property⟩
      invFun := fun z => ⟨Phi.symm z, backward z z.property⟩
      left_inv := fun z => Subtype.ext (Phi.symm_apply_apply z)
      right_inv := fun z => Subtype.ext (Phi.apply_symm_apply z)
      map_mul' := fun z w => Subtype.ext (map_mul Phi (z : F) (w : F))
      map_add' := fun z w => Subtype.ext (map_add Phi (z : F) (w : F)) }
  let alpha := e.trans (beta.trans e.symm)
  have backwards (z : S) : j (e.symm z) = (z : F) :=
    congrArg Subtype.val (e.apply_symm_apply z)
  refine ⟨alpha, ?_⟩
  intro z
  change j (e.symm (beta (e z))) = _
  rw [backwards]
  rfl

/-- An actual finite-order function-field action with affine abscissa
and scalar ordinate restricts to the entire odd coordinate ring. -/
theorem affine_curve_action
    {K F : Type*} [Field K] [Field F]
    (P : K[X]) (j : doubleCover P →+* F) (injective : Function.Injective j)
    (sigma : K ≃+* K) (Phi : F ≃+* F)
    (coefficients : ∀ c, Phi (j (scalar P c)) = j (scalar P (sigma c)))
    (a b d : K)
    (abscissa : Phi (j (xcoord P)) =
      j (scalar P a) + j (scalar P b) * j (xcoord P))
    (ordinate : Phi (j (ycoord P)) = j (scalar P d) * j (ycoord P))
    (n : ℕ) (positive : 0 < n) (order : ∀ z, (Phi^[n]) z = z) :
    ∃ alpha : doubleCover P ≃+* doubleCover P,
      (∀ z, j (alpha z) = Phi (j z)) ∧
      (∀ c, alpha (scalar P c) = scalar P (sigma c)) ∧
      alpha (xcoord P) = scalar P a + scalar P b * xcoord P ∧
      alpha (ycoord P) = scalar P d * ycoord P := by
  let S := j.range
  have forward : ∀ z ∈ S, Phi z ∈ S := by
    rintro z ⟨w, rfl⟩
    apply curve_coordinate_image_mem P (Phi.toRingHom.comp j) S
    · intro c
      exact ⟨scalar P (sigma c), (coefficients c).symm⟩
    · refine ⟨scalar P a + scalar P b * xcoord P, ?_⟩
      simpa only [map_add, map_mul] using abscissa.symm
    · refine ⟨scalar P d * ycoord P, ?_⟩
      simpa only [map_mul] using ordinate.symm
  have backward : ∀ z ∈ S, Phi.symm z ∈ S := by
    intro z hz
    exact BealCM.FiveFibre.CommonOpen.inverse_mem S Phi forward n positive order hz
  obtain ⟨alpha, square⟩ :=
    ring_action_of_range_stability j injective Phi forward backward
  refine ⟨alpha, square, ?_, ?_, ?_⟩
  · intro c
    apply injective
    rw [square, coefficients]
  · apply injective
    rw [square, abscissa, map_add, map_mul]
  · apply injective
    rw [square, ordinate, map_mul]

/-- Unit affine and ordinate coefficients give both directions of
stability on the actual integral coordinate ring. -/
theorem affine_curve_action_with_units
    {K F : Type*} [CommRing K] [CommRing F]
    (P : K[X]) (j : doubleCover P →+* F) (injective : Function.Injective j)
    (sigma : K ≃+* K) (Phi : F ≃+* F)
    (coefficients : ∀ c, Phi (j (scalar P c)) = j (scalar P (sigma c)))
    (a : K) (b d : Kˣ)
    (abscissa : Phi (j (xcoord P)) =
      j (scalar P a) + j (scalar P (b : K)) * j (xcoord P))
    (ordinate : Phi (j (ycoord P)) = j (scalar P (d : K)) * j (ycoord P)) :
    ∃ alpha : doubleCover P ≃+* doubleCover P,
      (∀ z, j (alpha z) = Phi (j z)) ∧
      (∀ c, alpha (scalar P c) = scalar P (sigma c)) ∧
      alpha (xcoord P) = scalar P a + scalar P (b : K) * xcoord P ∧
      alpha (ycoord P) = scalar P (d : K) * ycoord P := by
  let S := j.range
  have forward : ∀ z ∈ S, Phi z ∈ S := by
    rintro z ⟨w, rfl⟩
    apply curve_coordinate_image_mem P (Phi.toRingHom.comp j) S
    · intro c
      exact ⟨scalar P (sigma c), (coefficients c).symm⟩
    · refine ⟨scalar P a + scalar P (b : K) * xcoord P, ?_⟩
      simpa only [map_add, map_mul] using abscissa.symm
    · refine ⟨scalar P (d : K) * ycoord P, ?_⟩
      simpa only [map_mul] using ordinate.symm
  have inverseCoefficients (c : K) :
      Phi.symm (j (scalar P c)) = j (scalar P (sigma.symm c)) := by
    apply Phi.injective
    rw [Phi.apply_symm_apply, coefficients, sigma.apply_symm_apply]
  have inverseX :
      Phi.symm (j (xcoord P)) =
        j (scalar P (sigma.symm (↑b⁻¹ : K)) * (xcoord P - scalar P (sigma.symm a))) := by
    apply Phi.injective
    have cancel : j (scalar P (↑b⁻¹ : K)) * j (scalar P (b : K)) = 1 := by
      rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
    simp only [Phi.apply_symm_apply, map_mul, map_sub, coefficients, abscissa,
      sigma.apply_symm_apply]
    rw [add_sub_cancel_left, ← mul_assoc, cancel, one_mul]
  have inverseY :
      Phi.symm (j (ycoord P)) =
        j (scalar P (sigma.symm (↑d⁻¹ : K)) * ycoord P) := by
    apply Phi.injective
    have cancel : j (scalar P (↑d⁻¹ : K)) * j (scalar P (d : K)) = 1 := by
      rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
    simp only [Phi.apply_symm_apply, map_mul, coefficients, ordinate,
      sigma.apply_symm_apply]
    rw [← mul_assoc, cancel, one_mul]
  have backward : ∀ z ∈ S, Phi.symm z ∈ S := by
    rintro z ⟨w, rfl⟩
    apply curve_coordinate_image_mem P (Phi.symm.toRingHom.comp j) S
    · intro c
      exact ⟨scalar P (sigma.symm c), (inverseCoefficients c).symm⟩
    · exact ⟨scalar P (sigma.symm (↑b⁻¹ : K)) *
        (xcoord P - scalar P (sigma.symm a)), inverseX.symm⟩
    · exact ⟨scalar P (sigma.symm (↑d⁻¹ : K)) * ycoord P, inverseY.symm⟩
  obtain ⟨alpha, square⟩ :=
    ring_action_of_range_stability j injective Phi forward backward
  refine ⟨alpha, square, ?_, ?_, ?_⟩
  · intro c
    apply injective
    rw [square, coefficients]
  · apply injective
    rw [square, abscissa, map_add, map_mul]
  · apply injective
    rw [square, ordinate, map_mul]

/-- Nonzero coefficients over a field supply the units needed by the
integral restriction theorem, with arbitrary order for the field action. -/
theorem affine_curve_action_of_units
    {K F : Type*} [Field K] [Field F]
    (P : K[X]) (j : doubleCover P →+* F) (injective : Function.Injective j)
    (sigma : K ≃+* K) (Phi : F ≃+* F)
    (coefficients : ∀ c, Phi (j (scalar P c)) = j (scalar P (sigma c)))
    (a b d : K) (nonzeroB : b ≠ 0) (nonzeroD : d ≠ 0)
    (abscissa : Phi (j (xcoord P)) =
      j (scalar P a) + j (scalar P b) * j (xcoord P))
    (ordinate : Phi (j (ycoord P)) = j (scalar P d) * j (ycoord P)) :
    ∃ alpha : doubleCover P ≃+* doubleCover P,
      (∀ z, j (alpha z) = Phi (j z)) ∧
      (∀ c, alpha (scalar P c) = scalar P (sigma c)) ∧
      alpha (xcoord P) = scalar P a + scalar P b * xcoord P ∧
      alpha (ycoord P) = scalar P d * ycoord P :=
  affine_curve_action_with_units P j injective sigma Phi coefficients
    a (Units.mk0 b nonzeroB) (Units.mk0 d nonzeroD) abscissa ordinate

#print axioms curve_coordinate_image_mem
#print axioms ring_action_of_range_stability
#print axioms affine_curve_action_with_units
#print axioms affine_curve_action_of_units
#print axioms affine_curve_action

end
end BealCM.RealCorrespondence
