import Init

namespace MathFleet.W104.Degree26Normalization

theorem base_unit (d : Nat) (hu : Nat.gcd d 67108863 = 1) :
    Nat.gcd (d % 8191) 8191 = 1 := by
  have h := Nat.gcd_dvd_gcd_of_dvd_right d (by decide : 8191 ∣ 67108863)
  rw [hu] at h
  calc
    Nat.gcd (d % 8191) 8191 = Nat.gcd 8191 d := (Nat.gcd_rec 8191 d).symm
    _ = Nat.gcd d 8191 := Nat.gcd_comm _ _
    _ = 1 := Nat.eq_one_of_dvd_one h

theorem shift_restriction (d k : Nat) :
    (2 ^ k * d % 67108863) % 8191 = (2 ^ k * (d % 8191)) % 8191 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 8191 ∣ 67108863), Nat.mul_mod_mod]

theorem slot_index (u : Nat) (hu : u < 67108863) :
    u / 8191 < 8193 ∧ u % 8191 + 8191 * (u / 8191) = u :=
  ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 8191)).2 hu, Nat.mod_add_div _ _⟩

#print axioms base_unit
#print axioms shift_restriction
#print axioms slot_index

end MathFleet.W104.Degree26Normalization
