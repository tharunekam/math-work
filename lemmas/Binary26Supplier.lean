module
prelude
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Data.Fin.Basic
public import Init.Omega
public import Init.RCases
public import Init.ByCases
public import ModThreeElementary

/-! Powers of 2 congruent to −1 modulo 53 force two divisors
of the same binary successor. The factorization of 1 + 2^26 already appears in Table 1 of
Charles R. Wall, Fibonacci Quarterly 25 (1987), p. 313. -/
public section

namespace Binary26Supplier

theorem factorization : 1 + 2^26 = 5 * 53 * 157 * 1613 := by decide

private theorem prime_of_small_divisors {n bound : Nat} (hn : 2 ≤ n)
    (sq : n < (bound+1)*(bound+1))
    (trial : ∀ d : Fin (bound+1), 2 ≤ d.val → ¬d.val ∣ n) :
    ModThreeElementary.IsPrime n := by
  refine ⟨hn, ?_⟩
  intro a b hab
  by_cases ha : a = 1
  · exact Or.inl ha
  by_cases hb : b = 1
  · exact Or.inr hb
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at hab; omega
  have hb0 : b ≠ 0 := by intro hz; simp [hz] at hab; omega
  by_cases hsmall : a ≤ bound
  · exact False.elim ((trial ⟨a, by omega⟩ (show 2 ≤ a by omega)) ⟨b, hab⟩)
  by_cases hsmall' : b ≤ bound
  · exact False.elim ((trial ⟨b, by omega⟩ (show 2 ≤ b by omega))
      ⟨a, hab.trans (Nat.mul_comm _ _)⟩)
  have contradiction := Nat.mul_le_mul (show bound+1 ≤ a by omega) (show bound+1 ≤ b by omega)
  omega

theorem prime_five : ModThreeElementary.IsPrime 5 :=
  prime_of_small_divisors (bound := 2) (by decide) (by decide) (by decide)
theorem prime_53 : ModThreeElementary.IsPrime 53 :=
  prime_of_small_divisors (bound := 7) (by decide) (by decide) (by decide)
theorem prime_157 : ModThreeElementary.IsPrime 157 :=
  prime_of_small_divisors (bound := 12) (by decide) (by decide) (by decide)
theorem prime_1613 : ModThreeElementary.IsPrime 1613 :=
  prime_of_small_divisors (bound := 40) (by decide) (by decide) (by decide)

private theorem powers_of_one_mod {x m : Nat} (hm : 1 < m) (hx : x % m = 1) (k : Nat) :
    x ^ k % m = 1 := by
  induction k with
  | zero => exact Nat.mod_eq_of_lt hm
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, hx, ih]
    exact Nat.mod_eq_of_lt hm

/-- Any certified period of length 52 suffices to reduce every exponent
to the same finite window, even when 52 is not the least period. -/
private theorem reduce52 {m : Nat} (hm : 1 < m) (period : 2 ^ 52 % m = 1) (a : Nat) :
    2 ^ a % m = 2 ^ (a%52) % m := by
  calc
    _ = 2 ^ (a % 52 + 52 * (a / 52)) % m := congrArg (fun v : Nat => 2^v % m)
      (Nat.mod_add_div a 52).symm
    _ = _ := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
        powers_of_one_mod hm period, Nat.mul_one, Nat.mod_mod]

theorem cycle_53 (a : Nat) : 2^a % 53 = 2^(a%52) % 53 :=
  reduce52 (by decide) (by decide) a

private theorem period_window :
    ∀ r : Fin 52, (2^r.val % 53 = 1 ↔ r.val = 0) ∧
      (2^r.val % 53 = 52 ↔ r.val = 26) := by decide

/-- This characterizes the multiplicative order of 2 modulo 53. -/
theorem order_52 (a : Nat) : 2^a % 53 = 1 ↔ a % 52 = 0 := by
  rw [cycle_53]
  exact (period_window ⟨a%52, Nat.mod_lt _ (by decide)⟩).1

private theorem dvd_one_add_of_mod {x m r : Nat} (hm : 1 < m)
    (hx : x % m = r) (hr : 1 + r = m) : m ∣ 1 + x := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mod_eq_of_lt hm, hx, hr, Nat.mod_self]

theorem entry_26 (a : Nat) : 53 ∣ 1 + 2^a ↔ a % 52 = 26 := by
  have h : (2^a % 53 = 52) ↔ a%52 = 26 := by
    rw [cycle_53]
    exact (period_window ⟨a%52, Nat.mod_lt _ (by decide)⟩).2
  constructor
  · intro hd
    exact h.mp (by omega)
  · intro hr
    exact dvd_one_add_of_mod (by decide) (h.mpr hr) (by decide)

/-- Both primes from the exponent-26 factorization divide the binary successor whenever
53 does. This holds for every natural exponent without an upper bound. -/
theorem forced_pair {a : Nat} (h : 53 ∣ 1 + 2^a) :
    5 ∣ 1 + 2^a ∧ 1613 ∣ 1 + 2^a := by
  have e := (entry_26 a).mp h
  have h5 := reduce52 (m := 5) (by decide) (by decide) a
  have h1613 := reduce52 (m := 1613) (by decide) (by decide) a
  rw [e] at h5 h1613
  change 2^a % 5 = 4 at h5
  change 2^a % 1613 = 1612 at h1613
  exact ⟨dvd_one_add_of_mod (by decide) h5 (by decide),
    dvd_one_add_of_mod (by decide) h1613 (by decide)⟩

/-- Every odd multiple of 26 lies in the forbidden exponent class. -/
theorem odd_multiple {u : Nat} (hu : u%2=1) :
    53 ∣ 1 + 2^(26*u) ∧ 5 ∣ 1 + 2^(26*u) ∧ 1613 ∣ 1 + 2^(26*u) := by
  have h := (entry_26 (26*u)).mpr (by omega)
  exact ⟨h, forced_pair h⟩

/-- The two ordinary successors supply two factors of 3 to n. The ledger
and the absence of a repeated 3 are explicit hypotheses of this arithmetic lemma. -/
theorem exclude_53_of_pair_ledger {a n : Nat} (no9 : ¬9 ∣ n)
    (pair_ledger : 5 ∣ 1 + 2^a → 1613 ∣ 1 + 2^a → (1+5)*(1+1613) ∣ 2*n) :
    ¬53 ∣ 1 + 2^a := by
  intro h
  obtain ⟨h5,h1613⟩ := forced_pair h
  have hd := Nat.dvd_trans (by decide : 9 ∣ (1+5)*(1+1613)) (pair_ledger h5 h1613)
  apply no9
  have mod0 : (5*(2*n))%9=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hd 5)
  rw [show 5*(2*n) = n+n*9 by omega, Nat.add_mul_mod_self_right] at mod0
  exact Nat.dvd_of_mod_eq_zero mod0

end Binary26Supplier
