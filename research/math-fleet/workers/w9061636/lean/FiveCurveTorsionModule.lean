import FivePowerTorsion
import FiveGenericOddPoints
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Algebra.Module.ZMod

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section

/-- The full exponent-n torsion of the affine curve class group. -/
abbrev curveTorsion {K : Type*} [Field K] (P : Polynomial K)
    [IsDomain (IntegralTower.doubleCover P)] (n : ℕ) :=
  Additive (powerTorsion (ClassGroup (IntegralTower.doubleCover P)) n)

instance curveTorsionZModModule {K : Type*} [Field K] (P : Polynomial K)
    [IsDomain (IntegralTower.doubleCover P)] (n : ℕ) :
    Module (ZMod n) (curveTorsion P n) :=
  AddCommGroup.zmodModule (fun x => by
    apply Additive.ext
    apply Subtype.ext
    exact x.toMul.property)

/-- An actual class endomorphism preserves full curve torsion and is
linear for its canonical residue-prime scalars. -/
def curveTorsionMap {K : Type*} [Field K] (P : Polynomial K)
    [IsDomain (IntegralTower.doubleCover P)] (n : ℕ)
    (C : ClassGroup (IntegralTower.doubleCover P) →*
      ClassGroup (IntegralTower.doubleCover P)) :
    Module.End (ZMod n) (curveTorsion P n) :=
  (torsionAction n C).toAdditive.toZModLinearMap n

theorem curve_torsion_map_class {K : Type*} [Field K] (P : Polynomial K)
    [IsDomain (IntegralTower.doubleCover P)] (n : ℕ)
    (C : ClassGroup (IntegralTower.doubleCover P) →*
      ClassGroup (IntegralTower.doubleCover P))
    (x : curveTorsion P n) :
    (curveTorsionMap P n C x).toMul.val = C x.toMul.val := rfl

theorem curve_torsion_maps_commute {K : Type*} [Field K] (P : Polynomial K)
    [IsDomain (IntegralTower.doubleCover P)] (n : ℕ)
    (C A : ClassGroup (IntegralTower.doubleCover P) →*
      ClassGroup (IntegralTower.doubleCover P))
    (commutes : ∀ D, C (A D) = A (C D)) :
    curveTorsionMap P n C * curveTorsionMap P n A =
      curveTorsionMap P n A * curveTorsionMap P n C := by
  apply LinearMap.ext
  intro x
  apply Additive.ext
  apply Subtype.ext
  exact commutes x.toMul.val

#print axioms curveTorsionZModModule
#print axioms curveTorsionMap
#print axioms curve_torsion_map_class
#print axioms curve_torsion_maps_commute

end
end BealCM.FiveFibre.GeometricOdd
