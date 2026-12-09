import FiveClosedPrincipalBaseChange
import FiveDoubleCoverBaseChange
import Mathlib.RingTheory.DedekindDomain.Dvr

open Polynomial
open scoped nonZeroDivisors
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

theorem ordinate_nonzero {R : Type*} [CommRing R] [Nontrivial R]
    (P : R[X]) : ycoord P ≠ 0 := by
  intro zero
  have impossible : (1 : R[X]) = 0 := by
    simpa [ycoord] using congrArg QuadraticAlgebra.im zero
  exact one_ne_zero impossible

/-- The canonical ordinate-open map is faithful on every integral
quadratic model. -/
theorem ordinate_open_map_injective {R : Type*} [CommRing R] [Nontrivial R]
    (P : R[X]) [IsDomain (doubleCover P)] :
    Function.Injective (algebraMap (doubleCover P) (Localization.Away (ycoord P))) := by
  apply IsLocalization.injective (Localization.Away (ycoord P))
  rintro z ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (ordinate_nonzero P))

/-- The actual canonical ordinate localization of a Dedekind quadratic
curve is a Dedekind domain. -/
theorem ordinate_open_dedekind {R : Type*} [CommRing R] [Nontrivial R]
    (P : R[X]) [IsDedekindDomain (doubleCover P)] :
    IsDedekindDomain (Localization.Away (ycoord P)) := by
  apply IsLocalization.isDedekindDomain (doubleCover P)
    (M := Submonoid.powers (ycoord P)) ?_ (Localization.Away (ycoord P))
  rintro z ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (ordinate_nonzero P))

/-- Principal powers on the actual ordinate open are preserved by the
specified quadratic coefficient extension. -/
theorem ordinate_open_power_basechange {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : R[X]) (Q : S[X]) (polynomial : P.map f = Q)
    (I : Ideal (doubleCover P)) (m : ℕ)
    (principal :
      ((I.map (algebraMap (doubleCover P) (Localization.Away (ycoord P)))) ^ m).IsPrincipal) :
    (((I.map (doubleCoverMap f P Q polynomial)).map
      (algebraMap (doubleCover Q) (Localization.Away (ycoord Q)))) ^ m).IsPrincipal := by
  let changeCoefficients := doubleCoverMap f P Q polynomial
  have ordinate : changeCoefficients (ycoord P) = ycoord Q := by
    apply QuadraticAlgebra.ext <;> simp [changeCoefficients, doubleCoverMap, ycoord]
  have : IsLocalization.Away (changeCoefficients (ycoord P))
      (Localization.Away (ycoord Q)) := by
    rw [ordinate]
    infer_instance
  have source : ((I ^ m).map
      (algebraMap (doubleCover P) (Localization.Away (ycoord P)))).IsPrincipal := by
    rw [Ideal.map_pow]
    exact principal
  have result := localized_principal_basechange
    (Aopen := Localization.Away (ycoord P)) (Bopen := Localization.Away (ycoord Q))
    changeCoefficients (ycoord P) (I ^ m) source
  simpa only [Ideal.map_pow] using result

#print axioms ordinate_nonzero
#print axioms ordinate_open_map_injective
#print axioms ordinate_open_dedekind
#print axioms ordinate_open_power_basechange

end
end BealCM.FiveFibre.GeometricOdd
