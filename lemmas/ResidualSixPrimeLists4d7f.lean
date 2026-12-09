import ResidualSixRange4d7f
import ResidualFiveSieve5911

/-! Six-slot stripped Euler balances on increasing lists of odd primes. The divisor and coprimality arguments are from session 5911. -/

namespace ResidualEffectiveBound

/-- The elementary divisor characterization of an odd prime. -/
def oddPrimeDivisors4d7f (p : Nat) : Prop :=
  3 ≤ p ∧ p % 2 = 1 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem six_allowed_of_odd_prime {p : Nat} (hp : oddPrimeDivisors4d7f p) :
    3 ≤ p ∧ fiveOddCandidate5911 p = true := by
  obtain ⟨low, odd, divisors⟩ := hp
  have sieve (d : Nat) (large : 1 < d) : p = d ∨ p % d ≠ 0 := by
    by_cases dz : p % d = 0
    · have := divisors d (Nat.dvd_of_mod_eq_zero dz)
      exact Or.inl (by omega)
    · exact Or.inr dz
  exact ⟨low, by simpa [fiveOddCandidate5911, odd] using
    (And.intro (sieve 3 (by decide)) (sieve 5 (by decide)))⟩

theorem six_coprime_of_odd_prime_list (ps : List Nat)
    (prime : ∀ p ∈ ps, oddPrimeDivisors4d7f p)
    (sorted : ps.Pairwise (· < ·)) : SuccessorCoprime5911 ps := by
  induction ps with
  | nil => trivial
  | cons p xs ih =>
    have hp := prime p (List.mem_cons_self ..)
    have head := (List.pairwise_cons.mp sorted).1
    refine ⟨?_, ih (fun q hq => prime q (List.mem_cons_of_mem p hq)) (List.pairwise_cons.mp sorted).2⟩
    intro q hq
    have hprime := prime q hq
    change Nat.gcd (p+1) q = 1
    rcases hprime.2.2 _ (Nat.gcd_dvd_right (p+1) q) with one | eq
    · exact one
    · have dvd := Nat.gcd_dvd_left (p+1) q
      rw [eq] at dvd
      rcases List.mem_cons.mp hq with rfl | hq
      · have := (Nat.dvd_add_iff_right (Nat.dvd_refl _)).mpr dvd
        have low := hp.1
        have := Nat.le_of_dvd (by decide : 0 < 1) this
        omega
      · have pOdd := hp.2.1
        have qOdd := hprime.2.1
        have lt := head q hq
        have := Nat.le_of_dvd (Nat.zero_lt_succ p) dvd
        omega

/-- A six-slot solution of the exact integral Euler equation, expressed with natural divisibility. -/
def sixPrimeListResidual4d7f (N k₀ a : Nat) (ps : List Nat) : Prop :=
  k₀ ≤ a + 1 ∧ ps.length ≤ 6 ∧ (∀ p ∈ ps, oddPrimeDivisors4d7f p) ∧
    ps.Pairwise (· < ·) ∧ (2^a + 1)*numerator ps = 2^(a + 1 - k₀)*N*denominator ps

/-- Every solution below the cutoff occurs in the exact bounded computation. -/
theorem six_list_mem_below {N k₀ a cutoff : Nat} {ps : List Nat}
    (h : sixPrimeListResidual4d7f N k₀ a ps) (below : a < cutoff) :
    (a, ps) ∈ (List.range cutoff).flatMap (sixSlice4d7f N k₀) := by
  obtain ⟨ha, size, prime, sorted, balance⟩ := h
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr below, ?_⟩
  simp only [sixSlice4d7f, if_pos ha, List.mem_map]
  exact ⟨ps, mem_successorSearch5911_of_balance (Nat.zero_lt_succ _) size
    (fun p hp => six_allowed_of_odd_prime (prime p hp)) sorted
    (six_coprime_of_odd_prime_list ps prime sorted) balance, rfl⟩

private theorem odd_prime_of_bounded_divisors {p : Nat} (lower : 3 ≤ p) (odd : p % 2 = 1)
    (check : ∀ i : Fin (p+1), i.val ∣ p → i.val = 1 ∨ i.val = p) :
    oddPrimeDivisors4d7f p := by
  refine ⟨lower, odd, ?_⟩
  intro d hd
  have bounded := Nat.le_of_dvd (by omega : 0 < p) hd
  exact check ⟨d, by omega⟩ hd

/-- The exceptional exponent and its listed prime support solve the original balance. -/
theorem six_list_witness_7 : sixPrimeListResidual4d7f 7 3 6 [3,5,13] := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    exact odd_prime_of_bounded_divisors (by decide) (by decide) (by decide)

end ResidualEffectiveBound
