module
prelude
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Unitary53Arithmetic
/-- The repeated odd prime. -/
theorem prime53 : Nat.Prime 53 := by norm_num
end Unitary53Arithmetic
