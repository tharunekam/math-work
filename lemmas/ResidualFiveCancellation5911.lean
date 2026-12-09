import ResidualEffectiveBound

/-! Cancellation of successor factors from a stripped Euler product. -/

namespace ResidualEffectiveBound

private theorem coprime_denominator_of_entries {d : Nat} (xs : List Nat)
    (h : ∀ p ∈ xs, d.Coprime p) : d.Coprime (denominator xs) := by
  induction xs with
  | nil => simp [denominator]
  | cons p xs ih =>
    exact (h p (by simp)).mul_right (ih fun q hq => h q (by simp [hq]))

/-- If the successor of the least remaining factor is coprime to all remaining
factors, it must divide the accumulated coefficient on the right. Dividing
it out gives another integral balance with one fewer factor. -/
theorem residual_successor_cancellation {C B p : Nat} {xs : List Nat}
    (cop : ∀ q ∈ p :: xs, (p+1).Coprime q)
    (bal : C * numerator (p::xs) = B * denominator (p::xs)) :
    p+1 ∣ B ∧ C * numerator xs = (B / (p+1) * p) * denominator xs := by
  have divides : p+1 ∣ B := by
    apply (coprime_denominator_of_entries (p::xs) cop).dvd_of_dvd_mul_right
    rw [← bal, numerator, ← Nat.mul_assoc]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  obtain ⟨b, hb⟩ := divides
  refine ⟨⟨b, hb⟩, ?_⟩
  rw [hb, Nat.mul_div_cancel_left b (Nat.zero_lt_succ p)]
  apply Nat.eq_of_mul_eq_mul_left (n := p + 1) (Nat.zero_lt_succ p)
  calc
    (p+1) * (C * numerator xs) = C * numerator (p::xs) := by change (p + 1) * (C * numerator xs) = C * ((p + 1) * numerator xs); ac_rfl
    _ = B * denominator (p::xs) := bal
    _ = (p+1) * ((b*p) * denominator xs) := by rw [hb, denominator]; ac_rfl

end ResidualEffectiveBound
