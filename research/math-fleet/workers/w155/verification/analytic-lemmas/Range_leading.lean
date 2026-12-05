prelude
import Init.Tactics
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic

namespace OMA.A093811RangeArithmetic
theorem leading_bin {K n : Nat} (hK : 2≤K) (hnlo : 10^(K-1) ≤ n) (hnhi : n < 10^K) :
    let y := n/10^(K-2)
    10≤y ∧ y≤99 ∧ y*10^(K-2)≤n ∧ n<(y+1)*10^(K-2) := by
  dsimp only
  have pos : 0 < 10^(K-2) := Nat.pow_pos (by decide : 0 < 10)
  have ten : (10:Nat)*10^(K-2)=10^(K-1) := by
    change 10^1*10^(K-2)=_
    rw [← Nat.pow_add,show 1+(K-2)=K-1 by omega]
  have hundred : (100:Nat)*10^(K-2)=10^K := by
    change 10^2*10^(K-2)=_
    rw [← Nat.pow_add,show 2+(K-2)=K by omega]
  constructor
  · exact (Nat.le_div_iff_mul_le pos).mpr (by simpa only [ten] using hnlo)
  constructor
  · have bound : n/10^(K-2)<100 := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [hundred] using hnhi)
    omega
  constructor
  · exact Nat.div_mul_le_self n _
  · have rem := Nat.mod_lt n pos
    have split := Nat.mod_add_div n (10^(K-2))
    rw [Nat.mul_comm (10^(K-2))] at split
    rw [Nat.add_mul, Nat.one_mul]
    omega
end OMA.A093811RangeArithmetic
