prelude
import Init.Tactics
import Init.Omega
import Init.Data.Int.Pow
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic

namespace OMA.A093811RangeArithmetic
theorem final_divisors {K n v : Nat} (hK : 5 ≤ K) (hn : n < 10^K)
    (hq : 10^(K-5+1) ≤ n/v) (pair : v*(n/v)=n) : v < 100000 := by
  have hq' : 10^(K-5) ≤ n/v :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<10) (by omega : K-5 ≤ K-5+1)) hq
  have e : (100000:Nat)*10^(K-5)=10^K := by
    change 10^5*10^(K-5)=_
    rw [← Nat.pow_add,show 5+(K-5)=K by omega]
  apply Nat.lt_of_not_ge
  intro bad
  have contra := Nat.mul_le_mul bad hq'
  rw [e,pair] at contra
  omega
end OMA.A093811RangeArithmetic
