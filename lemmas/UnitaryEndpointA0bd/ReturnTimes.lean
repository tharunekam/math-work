module
prelude
public import PowerResidues
public import Init.Data.Nat.Gcd
public import Init.ByCases
public import Init.Omega

public section
namespace ReturnTimes

/-- A power modulo q depends only on the exponent modulo any positive period. -/
theorem power_at_remainder {A q K : Nat} (qbig : 1 < q)
    (period : A^K % q = 1) (t : Nat) : A^t % q = A^(t % K) % q := by
  have multiple : A^(K * (t / K)) % q = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod (A^K) (t / K) q, period, Nat.one_pow, Nat.mod_eq_of_lt qbig]
  calc
    A^t % q = (A^(t % K) * A^(K * (t / K))) % q := by
      rw [← Nat.pow_add, Nat.mod_add_div]
    _ = A^(t % K) % q := by
      rw [← Nat.mul_mod_mod _ (A^(K * (t / K))) q, multiple, Nat.mul_one]

/-- Euclid's algorithm on exponents preserves the property of returning to one. -/
theorem gcd_return {A q : Nat} (qbig : 1 < q) (m n : Nat) :
    A^m % q = 1 → A^n % q = 1 → A^(Nat.gcd m n) % q = 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ hn; simpa only [Nat.gcd_zero_left] using hn
  | H1 m n _ ih =>
    intro hm hn
    rw [Nat.gcd_rec]
    exact ih ((power_at_remainder qbig hm n).symm.trans hn) hm

/-- Ruling out the proper divisors of K rules out all shorter positive returns. -/
theorem primitive_of_proper_divisors {A q K : Nat} (qbig : 1 < q) (hK : 0 < K)
    (period : A^K % q = 1)
    (proper : ∀ r, r ∣ K → 0 < r → r < K → A^r % q ≠ 1) :
    ∀ r, 0 < r → r < K → A^r % q ≠ 1 := by
  intro r hr hlt ret
  have hpos := Nat.gcd_pos_of_pos_left r hK
  have hle := Nat.gcd_le_right K hr
  exact proper (Nat.gcd K r) (Nat.gcd_dvd_left K r) hpos (by omega)
    (gcd_return qbig K r period ret)

/-- For a least positive period K, each phase s < K has exactly one residue of exponents. -/
theorem residue_iff {A q K s t : Nat} (qbig : 1 < q) (hK : 0 < K) (hs : s < K)
    (period : A^K % q = 1)
    (primitive : ∀ r, 0 < r → r < K → A^r % q ≠ 1) :
    (A^t % q = A^s % q ↔ t % K = s) := by
  rw [power_at_remainder qbig period t]
  constructor
  · intro hit
    have bound := Nat.mod_lt t hK
    by_cases small : t % K < s
    · exact False.elim (DirectReturnPower.strictly_separated period primitive small hs hit)
    by_cases large : s < t % K
    · exact False.elim (DirectReturnPower.strictly_separated period primitive large bound hit.symm)
    omega
  · intro h
    rw [h]

/-- The natural-number divisibility form of the negative-one residue. -/
theorem negative_iff {q a : Nat} (qbig : 1 < q) : q ∣ a + 1 ↔ a % q = q - 1 := by
  constructor
  · intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [← Nat.mod_add_mod a q 1] at hz
    have hr := Nat.mod_lt a (Nat.zero_lt_of_lt qbig)
    by_cases small : a % q + 1 < q
    · rw [Nat.mod_eq_of_lt small] at hz
      omega
    · omega
  · intro hv
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod a q 1, hv, show q - 1 + 1 = q by omega, Nat.mod_self]

/-- If the negative phase occurs at s, all negative hits are exactly t ≡ s modulo K. -/
theorem negative_times {A q K s t : Nat} (qbig : 1 < q) (hK : 0 < K) (hs : s < K)
    (period : A^K % q = 1) (negative : q ∣ A^s + 1)
    (primitive : ∀ r, 0 < r → r < K → A^r % q ≠ 1) :
    (q ∣ A^t + 1 ↔ t % K = s) := by
  rw [negative_iff qbig, ← (negative_iff qbig).mp negative]
  exact residue_iff qbig hK hs period primitive

end ReturnTimes
