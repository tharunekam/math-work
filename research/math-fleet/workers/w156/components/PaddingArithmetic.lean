import Init

namespace OMA.A093811Tail

theorem padded_interval {t e v low high place out : Nat}
    (split : t = 0 ∨ e = 0) (room : 10^e ≤ place)
    (size : out+1 = (v/10^t+1)*10^e)
    (start : low*place*10^t ≤ v*10^e) (stop : v*10^e < high*place*10^t) :
    low*place ≤ out ∧ out < (high+1)*place := by
  rcases split with rfl | rfl
  · simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one] at size start stop
    rw [Nat.add_mul, Nat.one_mul] at size ⊢
    have pos : 0 < 10^e := Nat.pow_pos (by decide : 0<10)
    omega
  · simp only [Nat.pow_zero, Nat.mul_one] at size start stop
    have pos : 0 < 10^t := Nat.pow_pos (by decide : 0<10)
    have bottom := (Nat.le_div_iff_mul_le pos).mpr start
    have top := (Nat.div_lt_iff_lt_mul pos).mpr stop
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem padded_strict {e a b x y : Nat} (h : a < b)
    (left : x+1 = (a+1)*10^e) (right : y+1 = (b+1)*10^e) :
    x < y := by
  have lt : (a+1)*10^e < (b+1)*10^e :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide : 0<10))
  rw [← left, ← right] at lt
  omega

end OMA.A093811Tail
