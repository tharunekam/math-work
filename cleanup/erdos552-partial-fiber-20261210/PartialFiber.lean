import Mathlib

/-!
Algebraic support for the partial affine fiber construction, and exact
containment of its order interval in the forbidden-order search.
Not a formalization of the full finite graph construction.
-/

namespace Erdos552.PartialFiber

variable {F : Type*} [Field F]

theorem correction_product (a delta : F) (ha : a ≠ 0) :
    a * (delta / a) = delta := by
  field_simp

theorem correction_involutive (a delta : F) (ha : a ≠ 0) (hd : delta ≠ 0) :
    delta / (delta / a) = a := by
  apply (div_eq_iff (div_ne_zero hd ha)).2
  exact (correction_product a delta ha).symm

theorem correction_no_fixed (a delta : F) (ha : a ≠ 0)
    (hn : ∀ x : F, x * x ≠ delta) :
    delta / a ≠ a := by
  intro h
  have hp := correction_product a delta ha
  rw [h] at hp
  exact hn a hp

theorem correction_edge (a b delta : F) (ha : a ≠ 0) :
    -b + -(-delta - b) = a * (delta / a) := by
  rw [correction_product a delta ha]
  ring

theorem band_covered (c k N : ℕ) (hc : 2 ≤ c)
    (hlo : (k + c + 1)^2 ≤ N) (hhi : N < (k + c + 3)^2) :
    (k+1)*(k+2*c+1) ≤ N ∧ N ≤ (k+2*c+1)^2 := by
  have h₁ : (k+1)*(k+2*c+1) ≤ (k+c+1)^2 := by
    nlinarith [Nat.zero_le (c*c)]
  have h₂ : k+c+3 ≤ k+2*c+1 := by omega
  have h₃ : (k+c+3)^2 ≤ (k+2*c+1)^2 := by gcongr
  exact ⟨h₁.trans hlo, (Nat.le_of_lt hhi).trans h₃⟩

end Erdos552.PartialFiber

#print axioms Erdos552.PartialFiber.correction_product
#print axioms Erdos552.PartialFiber.correction_involutive
#print axioms Erdos552.PartialFiber.correction_no_fixed
#print axioms Erdos552.PartialFiber.correction_edge
#print axioms Erdos552.PartialFiber.band_covered
