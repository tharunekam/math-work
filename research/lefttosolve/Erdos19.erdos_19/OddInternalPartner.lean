import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity

/-!
An internal fixed-point-free partner map on a finite odd support must fail to
return some point to itself after two applications.
-/

namespace Erdos19Packing

/-- On an odd finite support, some point and its partner do not form a two-cycle.
For an involution the factors in the constant product of minus ones would
cancel in pairs, whereas an odd number of factors has product minus one. -/
theorem exists_broken_partner {α : Type*} [DecidableEq α] (A : Finset α) (f : α → α)
    (odd : Odd A.card) (stable : ∀ x ∈ A, f x ∈ A) (free : ∀ x ∈ A, f x ≠ x) :
    ∃ x ∈ A, f (f x) ≠ x := by
  classical
  by_contra missing
  have twice (x : α) (hx : x ∈ A) : f (f x) = x := by
    by_contra broken
    exact missing ⟨x, hx, broken⟩
  have paired := Finset.prod_involution (s := A) (f := fun _ => (-1 : ℤ))
    (fun x _ => f x) (fun _ _ => by decide) (fun x hx _ => free x hx) stable twice
  rw [Finset.prod_const, odd.neg_one_pow] at paired
  exact (by decide : (-1 : ℤ) ≠ 1) paired

end Erdos19Packing
