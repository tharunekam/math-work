import Std

namespace Level18CrossSeed

/-- For an odd cofactor, the middle residue modulo twice a proposed divisor
is equivalent to divisibility. The positive scaling factor may be arbitrary. -/
theorem middle_residue_iff_dvd {a t : Nat} (ha : 0 < a) (ht : t % 2 = 1) (d : Nat) :
    (a * t) % (2 * (a * d)) = a * d ↔ d ∣ t := by
  rw [show 2 * (a * d) = a * (d * 2) by ac_rfl, Nat.mul_mod_mul_left,
    Nat.mul_right_inj (by omega : a ≠ 0)]
  constructor
  · intro h
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hmod := Nat.mod_mod_of_dvd t (Nat.dvd_mul_right d 2)
    simpa only [h, Nat.mod_self] using hmod.symm
  · rintro ⟨k, rfl⟩
    have hk : k % 2 = 1 := by
      by_cases hz : k % 2 = 0
      · rw [Nat.mul_mod, hz, Nat.mul_zero] at ht
        contradiction
      · omega
    rw [Nat.mul_mod_mul_left, hk, Nat.mul_one]

end Level18CrossSeed
