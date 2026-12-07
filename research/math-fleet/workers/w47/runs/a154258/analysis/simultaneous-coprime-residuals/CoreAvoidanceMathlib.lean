module

prelude
public import CoreFibBridge
public import CoreDivisorAvoidance
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

abbrev MathlibAvoids (m n : Nat) : Prop :=
  ∀ d : Fin m → Nat, (∀ j, 1<d j) →
    ∃ s t, 1<s ∧ 1<t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
      let h := Nat.fib s + Nat.fib t^2
      3≤n-h ∧ Odd (n-h) ∧ ∀ j, ¬d j∣n-h

theorem avoids_mathlib_iff (m n : Nat) : Avoids m n ↔ MathlibAvoids m n := by
  constructor
  · intro avoid d hd
    obtain ⟨h,eligible,size,par,free⟩ := avoid d hd
    obtain ⟨s,t,hs,ht,odd,eq⟩ := eligible_mathlib.mp eligible
    refine ⟨s,t,hs,ht,odd,?_⟩
    dsimp only
    rw [eq]
    exact ⟨size,⟨(n-h)/2,by omega⟩,free⟩
  · intro avoid d hd
    obtain ⟨s,t,hs,ht,odd,size,par,free⟩ := avoid d hd
    let h := Nat.fib s + Nat.fib t^2
    have eligible : Eligible h := eligible_mathlib.mpr ⟨s,t,hs,ht,odd,rfl⟩
    obtain ⟨v,eq⟩ := par
    exact ⟨h,eligible,size,by dsimp [h]; omega,free⟩

#print axioms avoids_mathlib_iff
end A154258.ResidueCertificate.Core
