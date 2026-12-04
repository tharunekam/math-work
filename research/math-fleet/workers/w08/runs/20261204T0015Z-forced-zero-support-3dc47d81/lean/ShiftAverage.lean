import Mathlib

open scoped BigOperators

namespace ForcedZeroMatching

/-- Translating a finite cyclic index preserves the sum of a function. -/
theorem shiftSum {M : ℕ} [NeZero M] (f : Fin M → ℝ) (i : Fin M) :
    (∑ a : Fin M, f (a + i)) = ∑ a : Fin M, f a := by
  classical
  let e : Fin M ≃ Fin M :=
    { toFun := fun a => a + i
      invFun := fun a => a - i
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact Equiv.sum_comp e f

/-- Independent cyclic translations preserve the sum over a rectangle. -/
theorem shiftAverage {M N : ℕ} [NeZero M] [NeZero N]
    (f : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N) :
    (∑ a : Fin M, ∑ b : Fin N, f (a + i) (b + j)) =
      ∑ a : Fin M, ∑ b : Fin N, f a b := by
  calc
    (∑ a : Fin M, ∑ b : Fin N, f (a + i) (b + j)) =
        ∑ a : Fin M, ∑ b : Fin N, f (a + i) b :=
      Finset.sum_congr rfl (fun a _ => shiftSum (f (a + i)) j)
    _ = ∑ a : Fin M, ∑ b : Fin N, f a b :=
      shiftSum (fun a => ∑ b : Fin N, f a b) i

end ForcedZeroMatching
