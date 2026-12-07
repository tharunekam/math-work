import Mathlib

/-! The elementary specialization of the prime-input quadratic sieve to equal
Fibonacci indices. The analytic bound is an explicit argument to the final theorem. -/

namespace A154258.DiagonalAlmostPrimes

def offset (f : ℕ) := f ^ 2 + f - 2

def Admissible (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ℕ, 0 < a ∧ a < p ∧ a.Coprime p ∧ a ^ 2 % p ≠ d % p

def PrimeInputSieve : Prop :=
  ∀ d : ℕ, (¬ ∃ z : ℕ, d = z ^ 2) → Admissible d → ∀ B : ℕ,
    ∃ m : ℕ, B < m ∧ m.Prime ∧ (m ^ 2 - d).primeFactorsList.length ≤ 4

private theorem fib_shift (n : ℕ) : Nat.fib (n + 24) % 6 = Nat.fib n % 6 := by
  change Nat.fib (n + 23 + 1) % 6 = _
  rw [Nat.fib_add n 23]
  have h23 : Nat.fib 23 % 6 = 1 := by decide
  have h24 : Nat.fib (23 + 1) % 6 = 0 := by decide
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (Nat.fib (n + 1)), h23, h24]
  simp

theorem diagonal_residue (h : ℕ) : Nat.fib (24 * h + 7) % 6 = 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [show 24 * (h + 1) + 7 = 24 * h + 7 + 24 by omega, fib_shift, ih]

theorem offset_between {f : ℕ} (hf : 3 ≤ f) :
    f ^ 2 < offset f ∧ offset f < (f + 1) ^ 2 := by
  unfold offset
  have hh : (f + 1) ^ 2 = f ^ 2 + 2 * f + 1 := by ring
  omega

theorem offset_nonsquare {f : ℕ} (hf : 3 ≤ f) : ¬ ∃ z : ℕ, offset f = z ^ 2 := by
  rintro ⟨z, hz⟩
  obtain ⟨hl, hu⟩ := offset_between hf
  by_cases hz' : z ≤ f
  · have := Nat.pow_le_pow_left hz' 2
    omega
  · have hz'' : f + 1 ≤ z := by omega
    have := Nat.pow_le_pow_left hz'' 2
    omega

theorem offset_multiple {f : ℕ} (hf : f % 6 = 1) :
    offset f = 18 * (f / 6) * (2 * (f / 6) + 1) := by
  have he : f = 6 * (f / 6) + 1 := by omega
  have hpoly (t : ℕ) : (6 * t + 1) ^ 2 + (6 * t + 1) = 18 * t * (2 * t + 1) + 2 := by ring
  unfold offset
  calc
    f ^ 2 + f - 2 = ((6 * (f / 6) + 1) ^ 2 + (6 * (f / 6) + 1)) - 2 := by rw [← he]
    _ = _ := by rw [hpoly]; omega

theorem offset_admissible {f : ℕ} (hf : f % 6 = 1) : Admissible (offset f) := by
  intro p hp
  have hp2 := hp.two_le
  by_cases he : offset f % p = 1
  · have mult := offset_multiple hf
    have ha : offset f = 18 * ((f / 6) * (2 * (f / 6) + 1)) := by rw [mult, Nat.mul_assoc]
    have hn2 : p ≠ 2 := by rintro rfl; omega
    have hn3 : p ≠ 3 := by rintro rfl; omega
    have hn4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have h4 : 4 < p := by omega
    have h2 : 2 < p := by omega
    refine ⟨2, by decide, h2, (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h2)).symm, ?_⟩
    rw [he]
    change 4 % p ≠ 1
    rw [Nat.mod_eq_of_lt h4]
    decide
  · refine ⟨1, by decide, by omega, Nat.coprime_one_left _, ?_⟩
    simpa [Nat.mod_eq_of_lt (show 1 < p by omega)] using Ne.symm he

/-- Every lower bound for the common index and the prime input is exceeded. -/
theorem diagonal_almost_prime (sieve : PrimeInputSieve) (H B : ℕ) :
    ∃ k m r : ℕ, H < k ∧ 1 < k ∧ B < m ∧ m.Prime ∧ Odd (Nat.fib k) ∧ Odd r ∧
      (m - 1) ^ 2 < r ∧ r < m ^ 2 ∧ r.primeFactorsList.length ≤ 4 ∧
      r + Nat.fib k + Nat.fib k ^ 2 = m ^ 2 + 2 := by
  let k := 24 * H + 7
  let f := Nat.fib k
  have h6 : f % 6 = 1 := diagonal_residue H
  have h7 : 7 ≤ k := by dsimp [k]; omega
  have h13 : 13 ≤ f := Nat.fib_mono h7
  have h3 : 3 ≤ f := by omega
  have hl := (offset_between h3).1
  obtain ⟨m, hm, hp, hlen⟩ := sieve (offset f) (offset_nonsquare h3) (offset_admissible h6)
    (max B (offset f + 2))
  have hmB : B < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmd : offset f + 2 < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hm2 : 2 < m := by omega
  have hm1 : m - 1 + 1 = m := by omega
  have hsq : (m - 1) ^ 2 + 2 * (m - 1) + 1 = m ^ 2 := by
    calc
      (m - 1) ^ 2 + 2 * (m - 1) + 1 = (m - 1 + 1) ^ 2 := by ring
      _ = m ^ 2 := by rw [hm1]
  have hodd := hp.odd_of_ne_two (by omega)
  have hodd2 : Odd (m ^ 2) := hodd.pow
  obtain ⟨u, hu⟩ := hodd2
  have mult := offset_multiple h6
  have evenD : offset f = 2 * (9 * (f / 6) * (2 * (f / 6) + 1)) := by rw [mult]; ring
  have hfid : offset f + 2 = f ^ 2 + f := by unfold offset; omega
  refine ⟨k, m, m ^ 2 - offset f, ?_, ?_, hmB, hp, ⟨f / 2, ?_⟩, ⟨(m ^ 2 - offset f) / 2, ?_⟩,
    ?_, ?_, hlen, ?_⟩
  · dsimp [k]; omega
  · omega
  · change f = _; omega
  · omega
  · omega
  · omega
  · change m ^ 2 - offset f + f + f ^ 2 = m ^ 2 + 2
    omega

end A154258.DiagonalAlmostPrimes

#print axioms A154258.DiagonalAlmostPrimes.diagonal_almost_prime
