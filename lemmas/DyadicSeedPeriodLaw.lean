prelude
import DyadicPeriodDivisors

/-! Exact dyadic periods from a negative half-period and the proper divisors of the odd part. -/
namespace DyadicSeedPeriodLaw

private theorem pow_reduce {a q m : Nat} (hq : 1 < q)
    (period : a ^ m % q = 1) (e : Nat) :
    a ^ e % q = a ^ (e % m) % q := by
  have power : a ^ (m * (e / m)) % q = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, period, Nat.one_pow, Nat.mod_eq_of_lt hq]
  calc
    a ^ e % q = a ^ (m * (e / m) + e % m) % q :=
      congrArg (fun t => a ^ t % q) (Nat.div_add_mod e m).symm
    _ = _ := by rw [Nat.pow_add, Nat.mul_mod, power, Nat.one_mul, Nat.mod_mod]

private theorem period_multiple {a q m n : Nat} (hq : 1 < q) (divides : m ∣ n)
    (period : a ^ m % q = 1) : a ^ n % q = 1 := by
  rw [pow_reduce hq period, Nat.mod_eq_zero_of_dvd divides, Nat.pow_zero, Nat.mod_eq_of_lt hq]

private theorem period_gcd {a q : Nat} (hq : 1 < q) (m n : Nat)
    (hm : a ^ m % q = 1) (hn : a ^ n % q = 1) : a ^ Nat.gcd m n % q = 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simpa only [Nat.gcd_zero_left] using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih ((pow_reduce hq hm n).symm.trans hn) hm

private theorem half_congruence {m e : Nat} (pos : 0 < m) (h : 2 * m ∣ e + m) :
    e % (2 * m) = m := by
  obtain ⟨u, hu⟩ := h
  have hu_pos : 0 < u := by
    cases u with
    | zero => simp only [Nat.mul_zero] at hu; omega
    | succ => omega
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu_pos)
  rw [Nat.mul_succ] at hu
  have he : e = m + 2 * m * v := by omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem plus_one_iff_residue {x q : Nat} (hq : 1 < q) :
    q ∣ x + 1 ↔ x % q + 1 = q := by
  have bound := Nat.mod_lt x (Nat.zero_lt_of_lt hq)
  have hmod := Nat.mod_add_mod x q 1
  constructor
  · intro h
    have hh : (x % q + 1) % q = 0 := hmod.trans (Nat.mod_eq_zero_of_dvd h)
    by_cases small : x % q + 1 < q
    · rw [Nat.mod_eq_of_lt small] at hh
      omega
    · omega
  · intro h
    exact Nat.dvd_of_mod_eq_zero (hmod.symm.trans (by rw [h, Nat.mod_self]))


/-- Every period is a multiple of the displayed full order, including exponent zero. -/
theorem full_order {a k d q : Nat} (hd : 0 < d) (hq : 2 < q)
    (period : a^(2^(k+1)*d) % q = 1) (half : a^(2^k*d) % q + 1 = q)
    (proper : ∀ v, v ∣ d → v < d → a^(2^(k+1)*v) % q ≠ 1) (e : Nat) :
    a^e % q = 1 ↔ 2^(k+1)*d ∣ e := by
  have hq' : 1 < q := by omega
  refine ⟨fun he => DyadicPeriodDivisors.full_dvd_of_periods (P := fun t => a^t % q = 1)
    (k := k) hd (fun dv p => period_multiple hq' dv p)
    (fun hp hN => period_gcd hq' _ _ hN hp) he period ?_ proper,
    fun dv => period_multiple hq' dv period⟩
  omega

/-- The negative residue occurs exactly at the midpoint of the full period. -/
theorem negative_residue {a k d q : Nat} (hd : 0 < d) (hq : 2 < q)
    (period : a^(2^(k+1)*d) % q = 1) (half : a^(2^k*d) % q + 1 = q)
    (proper : ∀ v, v ∣ d → v < d → a^(2^(k+1)*v) % q ≠ 1) (e : Nat) :
    q ∣ a^e+1 ↔ e % (2^(k+1)*d) = 2^k*d := by
  let m := 2^k*d
  let N := 2^(k+1)*d
  have hq' : 1 < q := by omega
  have hm : 0 < m := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have hN : N = 2*m := by
    change 2^(k+1)*d = 2*(2^k*d)
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
  change q ∣ a ^ e + 1 ↔ e % N = m
  rw [plus_one_iff_residue hq']
  constructor
  · intro h
    have same : a ^ e % q = a ^ m % q := Nat.add_right_cancel (h.trans half.symm)
    have sum : a ^ (e + m) % q = 1 := by
      calc
        a ^ (e + m) % q = (a ^ e % q * (a ^ m % q)) % q := by
          rw [Nat.pow_add, ← Nat.mul_mod]
        _ = (a ^ m % q * (a ^ m % q)) % q := by rw [same]
        _ = a ^ (m + m) % q := by
          rw [Nat.pow_add]
          exact (Nat.mul_mod _ _ _).symm
        _ = 1 := by
          have twice : m + m = N := by omega
          rw [twice]
          exact period
    have div : N ∣ e + m := (full_order hd hq period half proper (e + m)).mp sum
    rw [hN] at div ⊢
    exact half_congruence hm div
  · intro congr
    change e % (2 ^ (k + 1) * d) = m at congr
    rw [pow_reduce hq' period e, congr]
    exact half

end DyadicSeedPeriodLaw
