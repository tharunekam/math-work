import Init

namespace MathFleet.W104.Degree28Normalization

theorem base_unit (d : Nat) (hu : Nat.gcd d 268435455 = 1) :
    Nat.gcd (d % 16383) 16383 = 1 := by
  have h := Nat.gcd_dvd_gcd_of_dvd_right d (by decide : 16383 ∣ 268435455)
  rw [hu] at h
  calc
    Nat.gcd (d % 16383) 16383 = Nat.gcd 16383 d := (Nat.gcd_rec 16383 d).symm
    _ = Nat.gcd d 16383 := Nat.gcd_comm _ _
    _ = 1 := Nat.eq_one_of_dvd_one h

theorem shift_restriction (d k : Nat) :
    (2 ^ k * d % 268435455) % 16383 = (2 ^ k * (d % 16383)) % 16383 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 16383 ∣ 268435455), Nat.mul_mod_mod]

theorem slot_index (u : Nat) (hu : u < 268435455) :
    u / 16383 < 16385 ∧ u % 16383 + 16383 * (u / 16383) = u :=
  ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 16383)).2 hu, Nat.mod_add_div _ _⟩

#print axioms base_unit
#print axioms shift_restriction
#print axioms slot_index

end MathFleet.W104.Degree28Normalization
