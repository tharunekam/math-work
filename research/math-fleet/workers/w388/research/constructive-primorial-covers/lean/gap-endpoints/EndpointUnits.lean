prelude
import Init.Omega
import Init.Data.Int.Pow
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Lemmas

namespace W388EndpointUnits

/-- A product over a dyadic interval, dropping factors above the cutoff. -/
def box (cap first : Nat) : Nat → Nat
  | 0 => if first ≤ cap then first else 1
  | depth + 1 =>
    if cap < first then 1 else box cap first depth * box cap (first + 2^depth) depth

theorem factor_dvd {cap d : Nat} (within : d ≤ cap) (first depth : Nat)
    (lower : first ≤ d) (upper : d < first + 2^depth) : d ∣ box cap first depth := by
  induction depth generalizing first with
  | zero =>
    simp only [Nat.pow_zero] at upper
    have eq : first=d := by omega
    simp [box, eq, within]
  | succ depth ih =>
    have starts : ¬ cap < first := by omega
    rw [box, if_neg starts]
    have size : 2^(depth+1) = 2^depth + 2^depth := by rw [Nat.pow_succ]; omega
    rw [size] at upper
    rcases Nat.lt_or_ge d (first + 2^depth) with before | after
    · exact Nat.dvd_trans (ih first lower before) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (ih (first+2^depth) after (by omega)) (Nat.dvd_mul_left _ _)

/-- A checked modular inverse of the whole product rules out every divisor in
    the interval at once. Its witness has only the bit length of the endpoint. -/
theorem no_small_divisor {cap start depth endpoint inverse : Nat}
    (inverse_check : (box cap start depth * inverse) % endpoint = 1)
    {d : Nat} (two : 2 ≤ d) (below : d ≤ cap)
    (lower : start ≤ d) (upper : d < start + 2^depth) : ¬ d ∣ endpoint := by
  intro divides
  have m := factor_dvd below start depth lower upper
  have prod := Nat.dvd_trans m (Nat.dvd_mul_right (box cap start depth) inverse)
  have rem := (Nat.dvd_mod_iff divides).2 prod
  rw [inverse_check] at rem
  have small := Nat.le_of_dvd (by decide : 0 < 1) rem
  omega

#print axioms factor_dvd
#print axioms no_small_divisor

end W388EndpointUnits
