prelude
import Init.Tactics
import Init.Omega
import Init.Data.Int.Pow
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic

namespace OMA.A093811RangeArithmetic
theorem head_positive {y c u : Nat} (hy : 10 ≤ y) (hc : 1 ≤ c) (hu : u ≤ 100) (up : 0 < u) :
    0 < y * 10^(c+1) / u := by
  apply (Nat.le_div_iff_mul_le up).mpr
  have sc : 100 ≤ 10^(c+1) := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 2≤c+1)
  have step := Nat.mul_le_mul hy sc
  omega
end OMA.A093811RangeArithmetic
