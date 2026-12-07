import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.Erdos936PrimeOrder

private theorem cube_of_complementary_factor (p t : ℕ)
    (hdiv : t ∣ 2 ^ (2 * p) - 2 ^ p + 1) :
    ((2 : ZMod t) ^ p) ^ 3 = -1 := by
  have hle : 2 ^ p ≤ 2 ^ (2 * p) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcast := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  rw [Nat.cast_add, Nat.cast_sub hle] at hcast
  have hquad : ((2 : ZMod t) ^ p) ^ 2 - (2 : ZMod t) ^ p + 1 = 0 := by
    simpa [two_mul, pow_add, pow_two] using hcast
  linear_combination ((2 : ZMod t) ^ p + 1) * hquad

end OMA.Erdos936PrimeOrder
