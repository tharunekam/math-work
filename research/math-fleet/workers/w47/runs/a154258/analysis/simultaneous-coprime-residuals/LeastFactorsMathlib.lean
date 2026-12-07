module

prelude
public import CoreRough53
public import Mathlib.Data.Nat.Prime.Defs
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

/-- The independently verified trial function agrees with Mathlib's least prime
factor on the entire nontrivial range. -/
theorem leastDivisor_eq_minFac {r : Nat} (size : 1 < r) : leastDivisor r = r.minFac := by
  obtain ⟨⟨big,dvd⟩,minimal⟩ := leastDivisor_spec size
  have p := Nat.minFac_prime (show r ≠ 1 by omega)
  exact Nat.le_antisymm (minimal _ p.one_lt (Nat.minFac_dvd _))
    (Nat.minFac_le_of_dvd (by omega) dvd)

/-- The shift, bound, odd residual and factor all use the same witness. -/
theorem distinct_least_prime_factors {n B : Nat} (avoid : AvoidsWithin 14 n B) :
    ∃ w : Fin 15 → Nat,
      (∀ i, AllowedIn n B (w i) ∧ (n-w i).minFac.Prime ∧
        (n-w i).minFac ∣ n-w i) ∧
      ∀ i j, (n-w i).minFac = (n-w j).minFac → i=j := by
  obtain ⟨w, good, different⟩ := fifteen_least_divisors avoid
  have size (i) : 1 < n-w i := by have h := (good i).1.2.2.1; omega
  refine ⟨w,fun i => ⟨(good i).1,Nat.minFac_prime (by have h := size i; omega),Nat.minFac_dvd _⟩,?_⟩
  intro i j same
  exact different i j ((leastDivisor_eq_minFac (size i)).trans
    (same.trans (leastDivisor_eq_minFac (size j)).symm))

/-- If none of the allowed residuals is prime, every one of the fifteen
different least primes has square at most its own residual. -/
theorem counterexample_least_factors {n B : Nat} (avoid : AvoidsWithin 14 n B)
    (composite : ∀ h, AllowedIn n B h → ¬(n-h).Prime) :
    ∃ w : Fin 15 → Nat,
      (∀ i, AllowedIn n B (w i) ∧ (n-w i).minFac.Prime ∧
        (n-w i).minFac ∣ n-w i ∧ (n-w i).minFac ^ 2 ≤ n-w i) ∧
      ∀ i j, (n-w i).minFac = (n-w j).minFac → i=j := by
  obtain ⟨w, good, different⟩ := distinct_least_prime_factors avoid
  refine ⟨w,fun i => ?_,different⟩
  obtain ⟨allowed,prime,dvd⟩ := good i
  have size := allowed.2.2.1
  exact ⟨allowed,prime,dvd,Nat.minFac_sq_le_self (by omega) (composite _ allowed)⟩

theorem one_least_factor_ge_fifty_three {n B : Nat} (avoid : AvoidsWithin 14 n B) :
    ∃ h, AllowedIn n B h ∧ 53 ≤ (n-h).minFac := by
  obtain ⟨h,good,large⟩ := rough_residual avoid
  have size := good.2.2.1
  refine ⟨h,good,?_⟩
  rw [←leastDivisor_eq_minFac (show 1<n-h by omega)]
  exact large

#print axioms leastDivisor_eq_minFac
#print axioms distinct_least_prime_factors
#print axioms counterexample_least_factors
#print axioms one_least_factor_ge_fifty_three
end A154258.ResidueCertificate.Core
