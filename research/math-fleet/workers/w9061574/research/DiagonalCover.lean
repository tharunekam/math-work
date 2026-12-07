import Mathlib

namespace Erdos203Work

/-- A single candidate used to cover two complete diagonals of the exponent grid. -/
def m : ℕ := 165952680463

theorem m_coprime : m.Coprime 6 := by decide

theorem power_mod_period {a d T : ℕ} (hp : a ^ T ≡ 1 [MOD d]) (t : ℕ) :
    a ^ t ≡ a ^ (t % T) [MOD d] := by
  have he : a ^ t = a ^ (t % T) * (a ^ T) ^ (t / T) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [he]
  simpa using (Nat.ModEq.refl (a ^ (t % T))).mul (hp.pow (t / T))

private def divisor (i : Fin 16) : ℕ :=
  if i.val % 2 = 0 then 7
  else if i.val % 4 = 1 then 37
  else if i.val % 8 = 3 then 1297
  else if i.val = 7 then 17
  else 98801

private theorem rows : ∀ i : Fin 16,
    1 < divisor i ∧ divisor i ≤ m ∧ 6 ^ 16 ≡ 1 [MOD divisor i] ∧
    divisor i ∣ 6 ^ i.val * (2 * m) + 1 := by decide

private theorem proper {d N : ℕ} (hd : 1 < d) (hN : d < N) (h : d ∣ N) :
    ¬ N.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d h with h1 | h2 <;> omega

theorem two_times_six (t : ℕ) : ¬ (6 ^ t * (2 * m) + 1).Prime := by
  let i : Fin 16 := ⟨t % 16, Nat.mod_lt _ (by decide)⟩
  obtain ⟨h1, h2, hp, hrow⟩ := rows i
  have he := ((power_mod_period hp t).mul_right (2 * m)).add_right 1
  have hd : divisor i ∣ 6 ^ t * (2 * m) + 1 :=
    (Nat.ModEq.dvd_iff he (dvd_refl _)).2 hrow
  have hpos : 1 ≤ (6 : ℕ) ^ t := Nat.one_le_pow _ _ (by decide)
  have hm : 0 < m := by decide
  apply proper h1 _ hd
  nlinarith

theorem three_times_six (t : ℕ) : ¬ (6 ^ t * (3 * m) + 1).Prime := by
  have h6 : (6 : ℕ) ≡ 1 [MOD 5] := by decide
  have he : 6 ^ t ≡ 1 [MOD 5] := by simpa using h6.pow t
  have hf := (he.mul_right (3 * m)).add_right 1
  have hd : 5 ∣ 6 ^ t * (3 * m) + 1 :=
    (Nat.ModEq.dvd_iff hf (dvd_refl _)).2 (by decide)
  have hpos : 1 ≤ (6 : ℕ) ^ t := Nat.one_le_pow _ _ (by decide)
  have hm : 5 ≤ m := by decide
  apply proper (by decide : 1 < 5) _ hd
  nlinarith

/-- Every point of each adjacent diagonal uses the same coprime multiplier. -/
theorem both_adjacent_diagonals (t : ℕ) :
    ¬ (2 ^ (t + 1) * 3 ^ t * m + 1).Prime ∧
    ¬ (2 ^ t * 3 ^ (t + 1) * m + 1).Prime := by
  have eq2 : 2 ^ (t + 1) * 3 ^ t * m + 1 = 6 ^ t * (2 * m) + 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow, pow_succ]
    ring
  have eq3 : 2 ^ t * 3 ^ (t + 1) * m + 1 = 6 ^ t * (3 * m) + 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow, pow_succ]
    ring
  rw [eq2, eq3]
  exact ⟨two_times_six t, three_times_six t⟩

end Erdos203Work
