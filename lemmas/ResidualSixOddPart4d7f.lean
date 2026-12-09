import Init

/-! Remove arbitrary powers of two from a successor-divisibility test. -/
namespace ResidualEffectiveBound

/-- Strip at most `fuel` factors of two. The zero-fuel value is a safe odd divisor. -/
def stripTwos4d7f : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, n =>
    if n % 2 = 0 then stripTwos4d7f fuel (n / 2) else n

/-- One more than the binary logarithm suffices to remove every factor of two. -/
def oddPart (n : Nat) : Nat := stripTwos4d7f (n.log2+1) n

private theorem strip_spec (fuel n : Nat) :
    stripTwos4d7f fuel n % 2 = 1 ∧ stripTwos4d7f fuel n ∣ n := by
  induction fuel generalizing n with
  | zero => simp [stripTwos4d7f]
  | succ fuel ih =>
    simp only [stripTwos4d7f]
    by_cases even : n % 2 = 0
    · simp only [if_pos even]
      have halves := ih (n / 2)
      have halvesDivide : n / 2 ∣ n := ⟨2, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero even)).symm⟩
      exact ⟨halves.1, Nat.dvd_trans halves.2 halvesDivide⟩
    · simp only [if_neg even]
      exact ⟨by omega, Nat.dvd_refl _⟩

theorem oddPart_spec (n : Nat) : oddPart n % 2 = 1 ∧ oddPart n ∣ n :=
  strip_spec (n.log2+1) n

theorem odd_dvd_of_dvd_two_pow_mul {m a R : Nat} (odd : m % 2 = 1)
    (h : m ∣ 2^a * R) : m ∣ R := by
  have cop : m.Coprime 2 := by
    change m.gcd 2 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec 2 m, odd]
    decide
  exact (cop.pow_right a).dvd_of_dvd_mul_left h

theorem odd_factor_of_successor_dvd {p a R e m : Nat} (h : p+1 ∣ 2^a * R)
    (factor : p+1 = 2^e * m) (odd : m % 2 = 1) : m ∣ R := by
  rw [factor] at h
  exact odd_dvd_of_dvd_two_pow_mul odd (Nat.dvd_trans (Nat.dvd_mul_left m (2^e)) h)

theorem oddPart_dvd_of_dvd_two_pow_mul {n a R : Nat} (h : n ∣ 2^a * R) : oddPart n ∣ R :=
  odd_dvd_of_dvd_two_pow_mul (oddPart_spec n).1 (Nat.dvd_trans (oddPart_spec n).2 h)

def oddSuccessorTest (p R : Nat) : Bool := decide (oddPart (p+1) ∣ R)

theorem oddSuccessorTest_of_dvd {p a R : Nat} (h : p+1 ∣ 2^a * R) :
    oddSuccessorTest p R = true := by
  exact decide_eq_true (oddPart_dvd_of_dvd_two_pow_mul h)

end ResidualEffectiveBound
