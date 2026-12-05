import Init

namespace MathFleet.W104.Degree22Normalization

theorem base_unit (d : Nat) (hu : Nat.gcd d 4194303 = 1) :
    Nat.gcd (d % 2047) 2047 = 1 := by
  have h := Nat.gcd_dvd_gcd_of_dvd_right d (by decide : 2047 ∣ 4194303)
  rw [hu] at h
  calc
    Nat.gcd (d % 2047) 2047 = Nat.gcd 2047 d := (Nat.gcd_rec 2047 d).symm
    _ = Nat.gcd d 2047 := Nat.gcd_comm _ _
    _ = 1 := Nat.eq_one_of_dvd_one h

theorem shift_restriction (d k : Nat) :
    (2 ^ k * d % 4194303) % 2047 = (2 ^ k * (d % 2047)) % 2047 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 2047 ∣ 4194303), Nat.mul_mod_mod]

theorem slot_index (u : Nat) (hu : u < 4194303) :
    u / 2047 < 2049 ∧ u % 2047 + 2047 * (u / 2047) = u :=
  ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 2047)).2 hu, Nat.mod_add_div _ _⟩

#print axioms base_unit
#print axioms shift_restriction
#print axioms slot_index

end MathFleet.W104.Degree22Normalization
