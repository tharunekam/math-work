import Init

namespace MathFleet.W104.Degree30Normalization

theorem base_unit (d : Nat) (hu : Nat.gcd d 1073741823 = 1) :
    Nat.gcd (d % 32767) 32767 = 1 := by
  have h := Nat.gcd_dvd_gcd_of_dvd_right d (by decide : 32767 ∣ 1073741823)
  rw [hu] at h
  calc
    Nat.gcd (d % 32767) 32767 = Nat.gcd 32767 d := (Nat.gcd_rec 32767 d).symm
    _ = Nat.gcd d 32767 := Nat.gcd_comm _ _
    _ = 1 := Nat.eq_one_of_dvd_one h

theorem shift_restriction (d k : Nat) :
    (2 ^ k * d % 1073741823) % 32767 = (2 ^ k * (d % 32767)) % 32767 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 32767 ∣ 1073741823), Nat.mul_mod_mod]

theorem slot_index (u : Nat) (hu : u < 1073741823) :
    u / 32767 < 32769 ∧ u % 32767 + 32767 * (u / 32767) = u :=
  ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 32767)).2 hu, Nat.mod_add_div _ _⟩

#print axioms base_unit
#print axioms shift_restriction
#print axioms slot_index

end MathFleet.W104.Degree30Normalization
