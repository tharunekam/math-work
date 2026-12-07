import Mathlib

namespace A226014

/-- The cycle count bound at the stable part of a prime power gives a strict
lower bound for any candidate multiplier B. -/
theorem ratio_lower_from_order_bound (p e t c B : ℕ) (hp : 1 < p) (ht : 0 < t)
    (hte : t ≤ e) (hc : c < (p-1)*p^(e-t)) (he : p^e = B*c+1) :
    p^(t-1) < B := by
  obtain ⟨u, heq⟩ := Nat.exists_eq_add_of_le hte
  have hdiff : e-t = u := by omega
  have hexp : e = (t-1)+u+1 := by omega
  have hpow : p^e = p * (p^(t-1)*p^u) := by
    rw [hexp, pow_succ', pow_add]
  rw [hdiff] at hc
  by_contra bad
  have hm := Nat.mul_le_mul_right c (show B ≤ p^(t-1) by omega)
  have hpos : 0 < p^(t-1) := pow_pos (by omega) _
  have hstrict := Nat.mul_lt_mul_of_pos_left hc hpos
  have hsplit : p * (p^(t-1)*p^u) = p^(t-1)*((p-1)*p^u)+p^(t-1)*p^u := by
    calc
      _ = ((p-1)+1)*(p^(t-1)*p^u) := congrArg (fun z : ℕ => z*(p^(t-1)*p^u)) (by omega)
      _ = _ := by ring
  have hz : 0 < p^(t-1)*p^u := Nat.mul_pos hpos (pow_pos (by omega) _)
  rw [hpow, hsplit] at he
  omega

end A226014

#print axioms A226014.ratio_lower_from_order_bound
