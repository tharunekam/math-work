import FiveDivisorCharacters
import FivePointProductClasses
import FiveCurveTorsionModule

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower ProjectiveCorrespondence

/-- Every actual geometric affine ideal class has a finite positive
point-divisor representative, with all multiplicities retained. -/
theorem curve_class_point_representative
    {K : Type*} [Field K] [IsAlgClosed K]
    (P : K[X]) [IsDedekindDomain (doubleCover P)]
    (D : ClassGroup (doubleCover P)) :
    ∃ (count : ℕ) (x y : Fin count → K),
      (∀ i, (y i) ^ 2 = P.eval (x i)) ∧ pointProductClass P x y = D := by
  classical
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  obtain ⟨count, primes, factorization⟩ := finite_prime_factorization I
  have coordinates (i : Fin count) :
      ∃ u v : K, v ^ 2 = P.eval u ∧ pointIdeal P u v = (primes i).asIdeal := by
    have : (primes i).asIdeal.IsMaximal :=
      (primes i).isPrime.isMaximal (primes i).ne_bot
    obtain ⟨u, v, point, equality⟩ := maximal_is_point P (primes i).asIdeal
    exact ⟨u, v, point, equality.symm⟩
  choose x y points ideals using coordinates
  refine ⟨count, x, y, points, ?_⟩
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Finset.univ.prod (fun i : Fin count => pointIdeal P (x i) (y i)) = I.val
  calc
    Finset.univ.prod (fun i : Fin count => pointIdeal P (x i) (y i)) =
        Finset.univ.prod (fun i : Fin count => (primes i).asIdeal) := by
      apply Finset.prod_congr rfl
      intro i _
      exact ideals i
    _ = I.val := by
      have equality := congrArg
        (fun J : (Ideal (doubleCover P))⁰ => (J : Ideal (doubleCover P))) factorization
      simpa [nonzeroPrimeIdeal] using equality

/-- A full geometric torsion class gives an actual affine principal
power relation for its finite point representative. -/
theorem curve_torsion_point_representative
    {K : Type*} [Field K] [IsAlgClosed K]
    (P : K[X]) [IsDedekindDomain (doubleCover P)]
    (n : ℕ) (D : curveTorsion P n) :
    ∃ (count : ℕ) (x y : Fin count → K),
      (∀ i, (y i) ^ 2 = P.eval (x i)) ∧
      (Finset.univ.prod (fun i : Fin count => pointIdeal P (x i) (y i)) ^ n).IsPrincipal ∧
      pointProductClass P x y = D.toMul.val := by
  obtain ⟨count, x, y, points, represents⟩ := curve_class_point_representative P D.toMul.val
  refine ⟨count, x, y, points, ?_, represents⟩
  apply (point_product_class_power_iff P x y n).mp
  rw [represents]
  exact D.toMul.property

/-- An indexed collection of actual geometric classes yields separate
finite point families and all of its individual torsion relations. -/
theorem curve_torsion_point_families
    {K ν : Type*} [Field K] [IsAlgClosed K]
    (P : K[X]) [IsDedekindDomain (doubleCover P)]
    (D : ν → ClassGroup (doubleCover P))
    (exponent : ν → ℕ) (torsion : ∀ j, (D j) ^ exponent j = 1) :
    ∃ (count : ν → ℕ) (x y : ∀ j, Fin (count j) → K),
      (∀ j i, (y j i) ^ 2 = P.eval (x j i)) ∧
      (∀ j,
        (Finset.univ.prod (fun i : Fin (count j) =>
          pointIdeal P (x j i) (y j i)) ^ exponent j).IsPrincipal) ∧
      ∀ j, pointProductClass P (x j) (y j) = D j := by
  classical
  choose count x y points represents using fun j => curve_class_point_representative P (D j)
  refine ⟨count, x, y, points, ?_, represents⟩
  intro j
  apply (point_product_class_power_iff P (x j) (y j) (exponent j)).mp
  rw [represents j]
  exact torsion j

#print axioms curve_class_point_representative
#print axioms curve_torsion_point_representative
#print axioms curve_torsion_point_families

end
end BealCM.FiveFibre.GeometricOdd
