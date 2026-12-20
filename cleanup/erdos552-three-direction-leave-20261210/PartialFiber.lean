import Mathlib

/-! Scalar repair identities for the partial-fiber construction. -/
namespace Erdos552.PartialFiber
variable {K : Type*} [Field K]

theorem reflection_involutive (l : K) :
    Function.Involutive (fun y : K => -l-y) := by
  intro y
  ring

theorem repair_closure (l x : K) (S : Set K)
    (hS : ∀ y ∈ S, -l-y ∈ S) (hx : -x ∈ S) :
    -(l-x) ∈ S := by
  have h := hS (-x) hx
  convert h using 1 <;> ring

theorem paired_edge (a b l x : K) (h : a*b=l) :
    x+(l-x)=a*b := by rw [h]; ring

theorem odd_band (k c : ℤ) (hc : 0 ≤ c) (hk : c^2 ≤ k) :
    (k+c+1)^2 ≤ (k+1)*(k+2*c+3) ∧
    (k+2)*(k+2*c+3) < (k+c+3)^2 := by
  have hk0 : 0 ≤ k := le_trans (sq_nonneg _) hk
  constructor <;> nlinarith [sq_nonneg c]

theorem even_band (k c : ℤ) (hc : 0 ≤ c) (hk : c^2 ≤ k) :
    (k+c+1)^2 ≤ (k+1)*(k+2*c+4) ∧
    (k+2)*(k+2*c+4) < (k+c+3)^2 := by
  have hk0 : 0 ≤ k := le_trans (sq_nonneg _) hk
  constructor <;> nlinarith [sq_nonneg c]

end Erdos552.PartialFiber

#print axioms Erdos552.PartialFiber.reflection_involutive
#print axioms Erdos552.PartialFiber.repair_closure
#print axioms Erdos552.PartialFiber.paired_edge
#print axioms Erdos552.PartialFiber.odd_band
#print axioms Erdos552.PartialFiber.even_band
