import FixedMenuComposite

namespace SunA154258.FixedMenu

/-- Arbitrarily large prime roots in any reduced progression have arbitrarily long
prescribed intervals just below their squares in which every integer has many large
distinct prime divisors. The divisors are strictly smaller than the integer. -/
theorem intervals_below_prime_squares (L B k M a X : ℕ) (hM : 0 < M) (ha : a.Coprime M) :
    ∃ m > X, m.Prime ∧ m ≡ a [MOD M] ∧ ∀ d : ℕ, 0 < d → d ≤ L →
      ∃ ps : Finset ℕ, ps.card = k ∧ ∀ q ∈ ps,
        q.Prime ∧ B < q ∧ q ∣ m ^ 2 - d ∧ q < m ^ 2 - d := by
  obtain ⟨m, large, prime, residue, covers⟩ :=
    many_prime_divisors (Finset.Icc 1 L) (fun _ mem => (Finset.mem_Icc.mp mem).1) B k M a X hM ha
  exact ⟨m, large, prime, residue, fun d pos le => covers d (Finset.mem_Icc.mpr ⟨pos, le⟩)⟩

/-- For arbitrarily large prime roots in any reduced progression, every original prime
representation of m²+2 uses a Fibonacci index beyond a given bound. -/
theorem unbounded_fibonacci_indices (K M a X : ℕ) (hM : 0 < M) (ha : a.Coprime M) :
    ∃ m > X, m.Prime ∧ m ≡ a [MOD M] ∧
      ∀ p i j : ℕ, p.Prime → 1 < i → 1 < j →
        p + Nat.fib i + (Nat.fib j) ^ 2 = m ^ 2 + 2 → K < i ∨ K < j := by
  obtain ⟨m, large, hm, residue, covers⟩ :=
    intervals_below_prime_squares (Nat.fib K + (Nat.fib K) ^ 2) 1 1 M a X hM ha
  refine ⟨m, large, hm, residue, ?_⟩
  intro p i j hp hi hj eq
  by_contra! small
  have ib := Nat.fib_mono small.1
  have jb := Nat.pow_le_pow_left (Nat.fib_mono small.2) 2
  have fi : 1 ≤ Nat.fib i := by simpa using (Nat.fib_mono (show 2 ≤ i by omega))
  have fj : 1 ≤ Nat.fib j := by simpa using (Nat.fib_mono (show 2 ≤ j by omega))
  let d := Nat.fib i + (Nat.fib j) ^ 2 - 2
  have fsq : 1 ≤ (Nat.fib j) ^ 2 := by simpa using Nat.pow_le_pow_left fj 2
  have offset : d + 2 = Nat.fib i + (Nat.fib j) ^ 2 := by dsimp [d]; omega
  have ep : p + d = m ^ 2 := by omega
  by_cases dz : d = 0
  · have same : p = m * m := by rw [pow_two] at ep; omega
    have div : m ∣ p := same ▸ dvd_mul_right _ _
    rcases (Nat.dvd_prime hp).mp div with one | inp
    · exact hm.ne_one one
    · have two := hm.two_le
      nlinarith
  · have lim : d ≤ Nat.fib K + Nat.fib K ^ 2 := by dsimp [d]; omega
    obtain ⟨ps, count, locked⟩ := covers d (Nat.pos_of_ne_zero dz) lim
    have nz : ps.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, mem⟩ := nz
    obtain ⟨hq, _, div, lt⟩ := locked q mem
    have residual : m ^ 2 - d = p := by omega
    rw [residual] at div lt
    rcases (Nat.dvd_prime hp).mp div with one | same
    · exact hq.ne_one one
    · omega

#print axioms intervals_below_prime_squares
#print axioms unbounded_fibonacci_indices
end SunA154258.FixedMenu
