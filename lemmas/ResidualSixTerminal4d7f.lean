import Init

/-! An exact divisor identity for a terminal factor in a dyadic Euler balance. -/

namespace ResidualEffectiveBound

/-- Write the limiting gap as `g`, the excess `g*p-C` as `d`, and the
quantity `t*g-C` as `u`. The limiting balance then factors as an exact
divisor identity. The statement over naturals avoids truncated subtraction. -/
theorem terminal_product_six4d7f {t C g p d u : Nat}
    (hp : g * p = C + d) (ht : t * g = C + u)
    (h : t * d = C * (p+1)) :
    u * d = C * (C+g) := by
  have a : (C+u)*d = C * (C+d+g) := calc
    (C+u)*d = (t*g)*d := by rw [ht]
    _ = g*(t*d) := by rw [Nat.mul_comm t g, Nat.mul_assoc]
    _ = g*(C*(p+1)) := by rw [h]
    _ = C*(g*p+g) := by rw [← Nat.mul_assoc, Nat.mul_comm g C, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    _ = C*(C+d+g) := by rw [hp]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at a
  rw [Nat.mul_add]
  omega

/-- A terminal successor therefore supplies a divisor of a coefficient that
contains no binary exponent. -/
theorem terminal_dvd_six4d7f {t C g p d u : Nat}
    (hp : g * p = C + d) (ht : t * g = C + u)
    (h : t * d = C * (p+1)) :
    u ∣ C * (C+g) := ⟨d, (terminal_product_six4d7f hp ht h).symm⟩

/-- In the physical last-factor equation, the right coefficient before the final
prime is written C+g. Eliminating that prime gives an exponent-dependent divisor
of a constant formed from the preceding factors. -/
theorem terminal_divisor_of_balance_six4d7f {t C g p : Nat} (hc : 0 < C)
    (h : (t+1)*C*(p+1) = t*(C+g)*p) :
    t*g-C ∣ C*(C+g) := by
  have eqn : t*(g*p) = t*C + C*(p+1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at h ⊢
    omega
  have gp : C ≤ g*p := by
    apply Nat.le_of_not_gt
    intro bad
    have le := Nat.mul_le_mul_left t (Nat.le_of_lt bad)
    have pos : 0 < C*(p+1) := Nat.mul_pos hc (Nat.zero_lt_succ p)
    rw [eqn] at le
    exact (Nat.not_lt_of_ge le) (Nat.lt_add_of_pos_right pos)
  have tg : C ≤ t*g := by
    apply Nat.le_of_not_gt
    intro bad
    have le := Nat.mul_le_mul_right p (Nat.le_of_lt bad)
    rw [← Nat.mul_assoc] at eqn
    rw [Nat.mul_add, Nat.mul_one] at eqn
    omega
  have hp : g*p = C + (g*p-C) := by omega
  have ht : t*g = C + (t*g-C) := by omega
  apply terminal_dvd_six4d7f hp ht
  rw [hp, Nat.mul_add] at eqn
  omega

/-- A uniform upper bound on the dyadic scale independent of the final prime. -/
theorem terminal_scale_bound_six4d7f {t C g p : Nat} (hc : 0 < C)
    (h : (t+1)*C*(p+1) = t*(C+g)*p) : t*g ≤ C*(C+g)+C := by
  have pos : 0 < C*(C+g) := Nat.mul_pos hc (by omega)
  have le := Nat.le_of_dvd pos (terminal_divisor_of_balance_six4d7f hc h)
  omega

end ResidualEffectiveBound
#print axioms ResidualEffectiveBound.terminal_divisor_of_balance_six4d7f
#print axioms ResidualEffectiveBound.terminal_scale_bound_six4d7f
