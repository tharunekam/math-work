import Init

namespace ResidualCofactor

private theorem square_one_mod {x q : Nat} (hx : 0 < x) (hq : 1 < q) (d : q ∣ x+1) :
    x^2 % q = 1 := by
  obtain ⟨t, ht⟩ := d
  have identity : x^2 = 1+(x-1)*(x+1) := by
    cases x with
    | zero => omega
    | succ x => simp [Nat.pow_two, Nat.mul_add, Nat.add_mul] <;> omega
  have mul : (x-1)*(q*t) = q*((x-1)*t) := by ac_rfl
  rw [identity, ht, mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- Removing any power of a from the successor of a divisor of a^h+1
leaves a factor whose order divides 2h. Primality is unnecessary. -/
theorem residual_order {q a b h s : Nat} (hq : 1 < q) (ha : 0 < a)
    (seed : q ∣ a^h+1) (form : q+1 = b*a^s) : q ∣ b^(h*2)-1 := by
  have base := square_one_mod (Nat.pow_pos ha) hq seed
  rw [← Nat.pow_mul] at base
  have apow : (a^s)^(h*2) % q = 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm s, Nat.pow_mul, Nat.pow_mod, base, Nat.one_pow,
      Nat.mod_eq_of_lt hq]
  have product : (b*a^s) % q = 1 := by
    rw [← form, Nat.add_mod_left, Nat.mod_eq_of_lt hq]
  have scaled : (b*a^s)^(h*2) % q = 1 := by
    rw [Nat.pow_mod, product, Nat.one_pow, Nat.mod_eq_of_lt hq]
  rw [Nat.mul_pow, Nat.mul_mod, apow, Nat.mul_one, Nat.mod_mod] at scaled
  have d := Nat.dvd_sub_mod (n := q) (b^(h*2))
  rwa [scaled] at d

/-- The residual-cofactor test at level 18. -/
theorem level18 {q c s : Nat} (hq : 1 < q) (seed : q ∣ 53^786432+1)
    (form : q+1 = 2*c*53^s) : q ∣ (2*c)^1572864-1 := by
  have d := residual_order (b := 2*c) hq (by decide : 0 < 53) seed form
  exact (show (786432 : Nat)*2 = 1572864 by decide) ▸ d

private theorem gcd_contra {q u v : Nat} (hq : 1 < q) (l : q ∣ u) (r : q ∣ v)
    (test : Nat.gcd u v = 1) : False := by
  have d := Nat.dvd_gcd l r
  rw [test] at d
  have h := Nat.eq_one_of_dvd_one d
  omega

set_option exponentiation.threshold 1572864 in
theorem excluded_by_gcd {q c s : Nat} (hq : 1 < q) (seed : q ∣ 53^786432+1)
    (test : Nat.gcd (53^786432+1) ((2*c)^1572864-1) = 1) :
    q+1 ≠ 2*c*53^s := by
  intro form
  exact gcd_contra hq seed (level18 hq seed form) test

/-- The dyadic seed congruence restricts every residual cofactor to 1 modulo four. -/
theorem mod_four {q c s : Nat} (res : q % 524288 = 1) (form : q+1 = 2*c*53^s) :
    c % 4 = 1 := by
  have q8 : q % 8 = 1 := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 8 ∣ 524288), res]
  have eq : q+1 = 2*(c*53^s) := by simpa only [Nat.mul_assoc] using form
  have small : (c*53^s) % 4 = 1 := by omega
  have base : 53^s % 4 = 1 := by rw [Nat.pow_mod]; simp
  rw [Nat.mul_mod, base, Nat.mul_one, Nat.mod_mod] at small
  exact small

private theorem power_mod_24 (s : Nat) : 53^s % 24 = if s%2 = 0 then 1 else 5 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    split <;> rename_i parity <;> simp_all <;> omega

/-- If q is also 1 modulo three, the parity of the removed exponent distinguishes
the two surviving residue classes of c modulo 24. -/
theorem mod_twenty_four {q c s : Nat} (res : q % 524288 = 1) (three : q % 3 = 1)
    (form : q+1 = 2*c*53^s) : c % 24 = if s%2=0 then 1 else 5 := by
  have q16 : q % 16 = 1 := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 16 ∣ 524288), res]
  have eq : q+1 = 2*(c*53^s) := by simpa only [Nat.mul_assoc] using form
  have small : (c*53^s) % 24 = 1 := by omega
  rw [Nat.mul_mod, power_mod_24] at small
  split at small <;> rename_i parity
  · simpa [parity] using small
  · simp only [if_neg parity]
    omega

end ResidualCofactor
