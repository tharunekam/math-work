prelude
import Init.Tactics
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic
import Init.Data.Int.Pow
import Init.Data.AC

namespace OMA.A093811Tail

/-- The integer separation argument used by @ordinarybob in A093811. -/
theorem separated {n a b qa qb ceiling step : Nat}
    (ha : a*qa=n) (hb : b*qb=n) (hqa : 0 < qa) (hab : a < b)
    (hA : qa ≤ ceiling) (hB : qb ≤ ceiling) (hstep : step*(ceiling*ceiling) ≤ n) :
    a+step ≤ b := by
  have hrev : qb < qa := by
    apply Nat.lt_of_not_ge
    intro wrong
    have first := Nat.mul_lt_mul_of_pos_right hab hqa
    have second := Nat.mul_le_mul_left b wrong
    omega
  obtain ⟨gap,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
  rw [eq] at hb ⊢
  have first := Nat.mul_le_mul_left a (show qb+1 ≤ qa by omega)
  rw [Nat.mul_add, Nat.mul_one, ha] at first
  rw [Nat.add_mul] at hb
  have lower : a ≤ gap*qb := by omega
  have bound : n ≤ gap*(ceiling*ceiling) := calc
    n = a*qa := ha.symm
    _ ≤ (gap*qb)*qa := Nat.mul_le_mul_right _ lower
    _ ≤ (gap*ceiling)*ceiling := Nat.mul_le_mul (Nat.mul_le_mul_left gap hB) hA
    _ = _ := Nat.mul_assoc _ _ _
  have pos := Nat.lt_of_lt_of_le hqa hA
  have gapBound := Nat.le_of_mul_le_mul_right (Nat.le_trans hstep bound) (Nat.mul_pos pos pos)
  omega

theorem divided_strict {a b t : Nat} (gap : a+10^t ≤ b) :
    a/10^t < b/10^t := by
  have cmp := Nat.div_le_div_right (c:=10^t) gap
  rw [Nat.add_div_right _ (Nat.pow_pos (by decide : 0<10))] at cmp
  exact cmp
end OMA.A093811Tail
