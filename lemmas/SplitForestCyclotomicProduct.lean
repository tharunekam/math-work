import SplitForestFactorGroups
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Int.NatAbs

/-!
# Cyclotomic root factors of an odd special component

The extra divisors of twice the exponent give the exact factors of A^d+1.
For odd d the degree-one factor is A+1. Dividing it by two gives an odd
product when A is one modulo four, to which the ordinary supplier theorem applies.
-/

namespace Erdos1052.SplitForestDyadic

open Polynomial
open scoped BigOperators

def extraIndices (d : Nat) : Finset Nat := (2 * d).divisors \ d.divisors

noncomputable def cycloValue (A j : Nat) : Nat := ((cyclotomic j ℤ).eval (A : ℤ)).natAbs

/-- The product uses precisely the cyclotomic factors left after cancellation
of X^d−1 from X^(2d)−1. -/
theorem cyclotomicProduct {A d : Nat} (big : 1 < A) (pos : 0 < d) :
    ∏ j ∈ extraIndices d, cycloValue A j = A ^ d + 1 := by
  have half : d ∣ 2 * d := Nat.dvd_mul_left d 2
  have doubled := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ half
    (by omega : 2 * d ≠ 0)
  have evaluated := congrArg (Polynomial.eval (A : ℤ)) doubled
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at evaluated
  have quad : (A : ℤ) ^ (2 * d) - 1 = ((A : ℤ) ^ d - 1) * ((A : ℤ) ^ d + 1) := by
    rw [Nat.mul_comm 2 d, pow_mul]
    ring
  have growth : (1 : ℤ) < (A : ℤ) ^ d := one_lt_pow₀ (by exact_mod_cast big) (by omega)
  have factors : (∏ j ∈ extraIndices d, (cyclotomic j ℤ).eval (A : ℤ)) = (A : ℤ) ^ d + 1 :=
    mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt growth)) (evaluated.trans quad)
  have cast : ((A ^ d + 1 : Nat) : ℤ) = (A : ℤ) ^ d + 1 := by push_cast; rfl
  calc
    _ = Int.natAbsHom (∏ j ∈ extraIndices d, (cyclotomic j ℤ).eval (A : ℤ)) :=
      (map_prod Int.natAbsHom _ _).symm
    _ = Int.natAbsHom ((A : ℤ) ^ d + 1) := congrArg _ factors
    _ = A ^ d + 1 := by rw [← cast]; rfl

/-- The degree-one factor is halved. All other factors keep their full integer values. -/
noncomputable def oddCofactors (A d : Nat) : List Nat :=
  (A + 1) / 2 :: ((extraIndices d).erase 2).toList.map (cycloValue A)

/-- The odd cofactor list accounts for every prime factor of (A^d+1)/2,
including multiplicity. -/
theorem oddCofactorProduct {A d : Nat} (big : 1 < A) (base : A % 4 = 1) (odd : Odd d) :
    2 * (oddCofactors A d).prod = A ^ d + 1 ∧ ¬ 2 ∣ (oddCofactors A d).prod := by
  obtain ⟨t, dt⟩ := odd
  have pos : 0 < d := by omega
  have notD : ¬ 2 ∣ d := by omega
  have belongs : 2 ∈ extraIndices d := by
    simp only [extraIndices, Finset.mem_sdiff, Nat.mem_divisors]
    exact ⟨⟨Nat.dvd_mul_right 2 d, by omega⟩, fun h => notD h.1⟩
  have c2 : cycloValue A 2 = A + 1 := by
    have cast : ((A + 1 : Nat) : ℤ) = (A : ℤ) + 1 := by simp
    rw [cycloValue, cyclotomic_two, eval_add, eval_X, eval_one, ← cast]
    rfl
  have split := (Finset.mul_prod_erase (extraIndices d) (cycloValue A) belongs).trans
    (cyclotomicProduct big pos)
  rw [c2] at split
  have exactProd : 2 * (oddCofactors A d).prod = A ^ d + 1 := by
    rw [oddCofactors, List.prod_cons, Finset.prod_map_toList, ← Nat.mul_assoc]
    rwa [show 2 * ((A + 1) / 2) = A + 1 by omega]
  have modPow : A ^ d % 4 = 1 := by rw [Nat.pow_mod, base, Nat.one_pow]
  exact ⟨exactProd, by omega⟩

/-- The actual ordinary forests for the cyclotomic factors of 53^(kd)+1:
all factors have their exact root product and share the global anchor bounds. -/
theorem cyclotomicGroupBounds {S : List Nat} {a e k d t : Nat} (nd : S.Nodup)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 53) (oddS : ∀ p ∈ S, p % 2 = 1)
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum S = 2 * 2 ^ a * 53 ^ e * S.prod)
    (binary : 65 ∣ 2 ^ a + 1) (level : 0 < k) (oddD : Odd d) (oddT : Odd t)
    (multiple : e = k * d * t) :
    let F := primeForest primes oddS unitary
    let xs := oddCofactors (53 ^ k) d
    let U := F.sectorVertices nd ((xs.map Nat.primeFactorsList).map groupSelector)
    (∀ x ∈ xs, (F.select nd (groupSelector x.primeFactorsList)).roots.prod = x) ∧
      64 * eulerNum U < 65 * U.prod ∧ (U.map successorBin).sum + 7 ≤ a := by
  have base : 53 ^ k % 4 = 1 := by rw [Nat.pow_mod, show 53 % 4 = 1 by decide, Nat.one_pow]
  obtain ⟨prod, no2⟩ := oddCofactorProduct (one_lt_pow₀ (by decide : 1 < 53) (by omega)) base oddD
  have small : (oddCofactors (53 ^ k) d).prod ∣ (53 ^ k) ^ d + 1 := by
    rw [← prod]
    exact Nat.dvd_mul_left _ 2
  have large : (53 ^ k) ^ d + 1 ∣ 53 ^ e + 1 := by
    simpa only [multiple, pow_mul, one_pow] using
      (oddT.nat_add_dvd_pow_add_pow (x := (53 ^ k) ^ d) (y := 1))
  exact divisorGroupBounds nd primes oddS unitary binary _ no2 (Nat.dvd_trans small large)

end Erdos1052.SplitForestDyadic
