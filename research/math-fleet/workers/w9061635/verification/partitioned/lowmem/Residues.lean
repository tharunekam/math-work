prelude
import Init.Data.Nat.Sqrt
import Init.Data.Nat.Bitwise
import Init.Data.List.TakeDrop
import Init.Data.List.Range
import Init.Data.List.Lemmas
import Init.Data.Nat.Mod
import Init.Data.Bool
namespace Screen

def hit (mask modulus x : Nat) := mask.testBit (x % modulus)

theorem hit_square (mask modulus x : Nat) (hm : 0 < modulus)
    (h : ∀ n : Fin modulus, hit mask modulus (n.val*n.val) = true)
    (isSq : x.sqrt ^ 2 = x) : hit mask modulus x = true := by
  let y := x.sqrt
  have e : y*y = x := by simpa [y,Nat.pow_succ] using isSq
  have small := h ⟨y % modulus, Nat.mod_lt _ hm⟩
  change mask.testBit (((y % modulus)*(y % modulus)) % modulus) = true at small
  change mask.testBit (x % modulus) = true
  rw [← e, Nat.mul_mod]
  exact small

end Screen
