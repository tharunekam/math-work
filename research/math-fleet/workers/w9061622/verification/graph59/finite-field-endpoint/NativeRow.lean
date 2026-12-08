import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Defs

/-! Replay the repaired row cast against the pinned `ZMod` ring using only
its definitions. The modulus casts to zero by computing in the concrete
finite cyclic ring. The main module uses Mathlib's `ZMod.natCast_self`. -/
namespace Erdos552.EndpointRow

private theorem modulus_zero (p : ℕ) : (p : ZMod p) = 0 := by
  cases p with
  | zero => rfl
  | succ k =>
    apply Fin.ext
    change (k+1) % (k+1) = 0
    exact Nat.mod_self _

theorem row {ι : Type*} [Fintype ι] (p : ℕ) (w : ι → ℤ)
    (row : ∑ v, w v = ((p+1 : ℕ) : ℤ)) : ∑ v, ((w v : ℤ) : ZMod p)*1 = 1 := by
  simp only [mul_one, ← Int.cast_sum, row, Nat.cast_add, Nat.cast_one]
  rw [Int.cast_add, Int.cast_natCast, Int.cast_one, modulus_zero, zero_add]

#print axioms row
end Erdos552.EndpointRow
