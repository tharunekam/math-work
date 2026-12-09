import FiveFunctionFieldGenerators
import FiveCommonOpenUnits
import Mathlib.Algebra.Ring.Subring.Basic

open Polynomial

namespace BealCM.RealCorrespondence

open BealCM.FiveFibre.IntegralTower BealCM.FiveFibre.GeometricOdd
noncomputable section

theorem curve_coordinate_image_mem
    {K F : Type*} [Field K] [CommRing F]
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
  let e : doubleCover P ≃+* S := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun x y h => injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let beta := BealCM.FiveFibre.CommonOpen.restrictAction S Phi forward n positive order
  let alpha := e.trans (beta.trans e.symm)
  have backwards (z : S) : j (e.symm z) = (z : F) :=
    congrArg Subtype.val (e.apply_symm_apply z)
  have square (z : doubleCover P) : j (alpha z) = Phi (j z) := by
    change j (e.symm (beta (e z))) = _
    rw [backwards]
    rfl
  refine ⟨alpha, square, ?_, ?_, ?_⟩
  · intro c
    apply injective
    rw [square, coefficients]
  · apply injective
    rw [square, abscissa, map_add, map_mul]
  · apply injective
    rw [square, ordinate, map_mul]

#print axioms curve_coordinate_image_mem
#print axioms affine_curve_action

end
end BealCM.RealCorrespondence
