module

prelude
public import CoreFibBridge
public import LeastFactorsMathlib
public import LeastWitnessCutoff
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

/-- All fifteen least factors use the original Nat.fib witnesses and Mathlib's Nat.minFac. -/
theorem fifteen_canonical_least_from_1071
    (avoid : ∀ n, 1158 ≤ n → AvoidsWithin 14 n 142132)
    (n : Nat) (large : 1071 ≤ n) :
    ∃ w : Fin 15 → Nat,
      (∀ i, (∃ s t : Nat, 1 < s ∧ 1 < t ∧
          (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ Nat.fib s + Nat.fib t ^ 2 = w i) ∧
        w i ≤ 142132 ∧ 3 ≤ n-w i ∧ (n-w i)%2=1 ∧
        (n-w i).minFac.Prime ∧ (n-w i).minFac ∣ n-w i) ∧
      ∀ i j, (n-w i).minFac=(n-w j).minFac → i=j := by
  obtain ⟨w,good,diff⟩ := fifteen_least_from_1071 avoid n large
  have size (i) : 1 < n-w i := by have low := (good i).2.2.1; omega
  refine ⟨w,fun i => ?_,?_⟩
  · obtain ⟨e,b,lower,od⟩ := good i
    exact ⟨eligible_mathlib.mp e,b,lower,od,Nat.minFac_prime (by omega),Nat.minFac_dvd _⟩
  · intro i j eq
    exact diff i j ((leastDivisor_eq_minFac (size i)).trans
      (eq.trans (leastDivisor_eq_minFac (size j)).symm))

#print axioms fifteen_canonical_least_from_1071
end A154258.ResidueCertificate.Core
