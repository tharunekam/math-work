import DiagonalAlmostPrimes

namespace A154258.TriangularPrimeIndices

open A154258.DiagonalAlmostPrimes

def shift (i j : ℕ) := Nat.fib i + Nat.fib j ^ 2

def candidate (i j : ℕ) : Prop :=
  Nat.fib i % 2 = 1 ∧ Nat.fib j % 2 = 1 ∧ shift i j % 3 ≠ 0

instance (i j : ℕ) : Decidable (candidate i j) := by unfold candidate; infer_instance

private theorem sq_mod_two (x : ℕ) : x ^ 2 % 2 = x % 2 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  calc
    _ = (x % 2) ^ 2 % 2 := Nat.pow_mod x 2 2
    _ = _ := by rcases h with h | h <;> rw [h] <;> decide

private theorem not_three {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) : ¬ 3 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · exact h3 h.symm

/-- Every fixed pair outside the local classes fails at sufficiently large prime roots. -/
theorem original_forces_classes {m p i j : ℕ} (hm : m.Prime) (hp : p.Prime)
    (hm3 : m ≠ 3) (hm2 : m ≠ 2) (hp3 : p ≠ 3) (hp2 : Odd p)
    (eligible : Odd (Nat.fib i) ∨ Odd (Nat.fib j))
    (eqn : p + Nat.fib i + Nat.fib j ^ 2 = m ^ 2 + 2) : candidate i j := by
  obtain ⟨s, es⟩ := hp2
  obtain ⟨u, eu⟩ := hm.odd_of_ne_two hm2
  have em := sq_mod_two m
  have ef := sq_mod_two (Nat.fib j)
  have hmdiv := not_three hm hm3
  have hpdiv := not_three hp hp3
  have hmr : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hm9 : m ^ 2 % 3 = 1 := by
    calc
      _ = (m % 3) ^ 2 % 3 := Nat.pow_mod m 2 3
      _ = _ := by rcases hmr with h | h <;> rw [h] <;> decide
  unfold candidate shift
  rcases eligible with ⟨v, hv⟩ | ⟨v, hv⟩ <;> omega

theorem triangular_nonsquare {i j : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) :
    ¬ ∃ z : ℕ, shift i j - 2 = z ^ 2 := by
  have h3 : 3 ≤ Nat.fib i := Nat.fib_mono hi
  have hle := Nat.fib_mono hij
  have nextSq : (Nat.fib j + 1) ^ 2 = Nat.fib j ^ 2 + 2 * Nat.fib j + 1 := by ring
  unfold shift
  rintro ⟨z, hz⟩
  by_cases h : z ≤ Nat.fib j
  · have := Nat.pow_le_pow_left h 2; omega
  · have := Nat.pow_le_pow_left (show Nat.fib j + 1 ≤ z by omega) 2; omega

theorem local_quadratic {d : ℕ} (h2 : d % 2 = 0) (h3 : d % 3 ≠ 1) : Admissible d := by
  intro p hp
  have hb := hp.two_le
  by_cases hd : d % p = 1
  · have hn2 : p ≠ 2 := by rintro rfl; omega
    have hn3 : p ≠ 3 := by rintro rfl; omega
    have hn4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have h4 : 4 < p := by omega
    have hs : 2 < p := by omega
    refine ⟨2, by decide, hs, (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hs)).symm, ?_⟩
    rw [hd]
    change 4 % p ≠ 1
    rw [Nat.mod_eq_of_lt h4]
    decide
  · refine ⟨1, by decide, by omega, Nat.coprime_one_left _, ?_⟩
    simpa [Nat.mod_eq_of_lt (show 1 < p by omega)] using Ne.symm hd

theorem surviving_pairs {i j : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) (h : candidate i j)
    (sieve : PrimeInputSieve) (B : ℕ) :
    ∃ m p : ℕ, B < m ∧ m.Prime ∧ Odd p ∧ (m - 1) ^ 2 < p ∧ p < m ^ 2 ∧
      p.primeFactorsList.length ≤ 4 ∧ p + Nat.fib i + Nat.fib j ^ 2 = m ^ 2 + 2 := by
  obtain ⟨hfi, hfj, hmod⟩ := h
  have h3 : 3 ≤ Nat.fib i := Nat.fib_mono hi
  let d := shift i j - 2
  have hd : d + 2 = shift i j := by dsimp [d, shift]; omega
  have hfj2 := sq_mod_two (Nat.fib j)
  have h2 : d % 2 = 0 := by dsimp [shift] at hd; omega
  have hc := local_quadratic h2 (show d % 3 ≠ 1 by omega)
  obtain ⟨m, hm, hr, hlen⟩ := sieve d (triangular_nonsquare hi hij) hc (max B (d + 4))
  have hB : B < m := lt_of_le_of_lt (le_max_left _ _) hm
  have dd : d + 4 < m := lt_of_le_of_lt (le_max_right _ _) hm
  have sq : (m - 1) ^ 2 + 2 * m = m ^ 2 + 1 := by
    cases m with
    | zero => omega
    | succ t => simp only [Nat.succ_sub_one]; ring
  have ho : Odd (m ^ 2) := (hr.odd_of_ne_two (by omega)).pow
  obtain ⟨w, hw⟩ := ho
  refine ⟨m, m ^ 2 - d, hB, hr, ⟨(m ^ 2 - d) / 2, by omega⟩, by omega, ?_, hlen, ?_⟩
  · dsimp [shift] at hd; omega
  · dsimp [shift] at hd; omega

private theorem period (n : ℕ) : Nat.fib (n + 24) % 6 = Nat.fib n % 6 := by
  change Nat.fib (n + 23 + 1) % 6 = _
  rw [Nat.fib_add n 23]
  have h23 : Nat.fib 23 % 6 = 1 := by decide
  have h24 : Nat.fib (23 + 1) % 6 = 0 := by decide
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod (Nat.fib (n + 1)), h23, h24]
  simp

private theorem fib_class (n : ℕ) : Nat.fib n % 6 = Nat.fib (n % 24) % 6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 24
    · rw [Nat.mod_eq_of_lt small]
    · have he : n - 24 + 24 = n := by omega
      obtain h := period (n - 24)
      rw [he, ih (n - 24) (by omega)] at h
      rwa [show (n - 24) % 24 = n % 24 by omega] at h

private theorem residue_compatible {a b c d : ℕ} (hac : a % 6 = c % 6) (hbd : b % 6 = d % 6) :
    (a % 2 = 1 ∧ b % 2 = 1 ∧ (a + b ^ 2) % 3 ≠ 0) ↔
    (c % 2 = 1 ∧ d % 2 = 1 ∧ (c + d ^ 2) % 3 ≠ 0) := by
  have ha3 : a ≡ c [MOD 3] := by unfold Nat.ModEq; omega
  have hb3 : b ≡ d [MOD 3] := by unfold Nat.ModEq; omega
  have hs := ha3.add (hb3.pow 2)
  change (a + b ^ 2) % 3 = (c + d ^ 2) % 3 at hs
  omega

theorem candidate_period (i j : ℕ) : candidate i j ↔ candidate (i % 24) (j % 24) :=
  residue_compatible (fib_class i) (fib_class j)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem residue_count : (((Finset.range 24) ×ˢ (Finset.range 24)).filter
    (fun x => candidate x.1 x.2)).card = 168 := by decide +kernel

end A154258.TriangularPrimeIndices

#print axioms A154258.TriangularPrimeIndices.original_forces_classes
#print axioms A154258.TriangularPrimeIndices.surviving_pairs
#print axioms A154258.TriangularPrimeIndices.residue_count
