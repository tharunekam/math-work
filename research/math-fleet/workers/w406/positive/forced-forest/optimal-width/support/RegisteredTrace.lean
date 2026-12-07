import MathFleet.W406.TraceRatio
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! TheBarLab's registered finite-43 edge has an exact rational multiplier.
This identifies terminal vertices over an arbitrary registered trace from
`(43,2,2^24,{13,19,31,43})` by a product of its inserted primes. -/
open Finset

namespace MathFleet.W406.TraceRatio

def twiceK (c : ℕ) (X : Finset ℕ) := 2 * (3^(c+1) * (∏ r ∈ X, r))

def Registered (c D : ℕ) (X : Finset ℕ) (ps : List ℕ) : Prop :=
  Trace (2^24) (twiceK 2 {13,19,31,43}) D (twiceK c X) ps

theorem registered_root : Registered 2 (2^24) {13,19,31,43} [] := Trace.root

theorem registered_step {c D k j p : ℕ} {X U : Finset ℕ} {ps : List ℕ}
    (past : Registered c D X ps) (positive : 0 < p) (hj : j ≤ c)
    (sub : U ⊆ X) (fresh : p ∉ X \ U)
    (factor : 2^k * 3^j * (∏ f ∈ U, f) = p+1) :
    Registered (c-j) (D*2^k) (insert p (X \ U)) (p::ps) := by
  let a := 3^j * (∏ f ∈ U, f)
  have factored : 2^k * a = p+1 := by
    simpa only [a, Nat.mul_assoc] using factor
  have pos : 0 < a := by
    by_cases vanished : a = 0
    · rw [vanished, Nat.mul_zero] at factored
      omega
    · omega
  have powers : 3^(c-j+1) * 3^j = (3:ℕ)^(c+1) := by
    rw [← pow_add]
    congr 1
    omega
  have products : (∏ f ∈ X \ U, f) * (∏ f ∈ U, f) = ∏ f ∈ X, f :=
    Finset.prod_sdiff (f := fun f : ℕ => f) sub
  apply Trace.step past pos positive
  · rw [Nat.mul_assoc, factored]
  · dsimp only [twiceK, a]
    rw [Finset.prod_insert fresh]
    calc
      _ = 2*p*(3^(c-j+1)*3^j)*((∏ f ∈ X \ U,f)*(∏ f ∈ U,f)) := by ac_rfl
      _ = _ := by rw [powers, products]; ac_rfl

/-- The certificate's original numbers reduce to the coprime ratio
`8388608 / 8889777`. A terminal trace crosses its reciprocal. -/
theorem registered_terminal_iff {c D : ℕ} {X : Finset ℕ} {ps : List ℕ}
    (past : Registered c D X ps) (current : 0 < twiceK c X) :
    twiceK c X ≤ D ↔ 8889777 * denominators ps ≤ 8388608 * numerators ps := by
  have root : twiceK 2 {13,19,31,43} = 17779554 := by decide +kernel
  have pos : 0 < twiceK 2 {13,19,31,43} := by rw [root]; decide
  rw [Trace.terminal_iff past pos current, root]
  change 17779554 * denominators ps ≤ 16777216 * numerators ps ↔ _
  omega

#print axioms registered_root
#print axioms registered_step
#print axioms registered_terminal_iff
end MathFleet.W406.TraceRatio
