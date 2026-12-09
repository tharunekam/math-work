import ResidualFiveRange5911
import ResidualFiveSieve5911
import ResidualFiveCase315911
import ResidualFiveCase415911
import ResidualFiveCase535911
import ResidualFiveCase75911

/-! The five-factor classifications for increasing lists of odd primes, using
only natural divisibility and the kernel-checked exponent computations. -/

namespace ResidualEffectiveBound

/-- The elementary divisor characterization of an odd prime. -/
def oddPrimeDivisors5911 (p : Nat) : Prop :=
  3 ≤ p ∧ p % 2 = 1 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem accepted_odd_prime {p : Nat} (hp : oddPrimeDivisors5911 p) :
    3 ≤ p ∧ fiveOddCandidate5911 p = true := by
  obtain ⟨low, odd, divisors⟩ := hp
  have sieve (d : Nat) (large : 1 < d) : p = d ∨ p % d ≠ 0 := by
    by_cases dz : p % d = 0
    · have := divisors d (Nat.dvd_of_mod_eq_zero dz)
      exact Or.inl (by omega)
    · exact Or.inr dz
  exact ⟨low, by simpa [fiveOddCandidate5911, odd] using
    (And.intro (sieve 3 (by decide)) (sieve 5 (by decide)))⟩

theorem successor_coprime_of_odd_prime_list (ps : List Nat)
    (prime : ∀ p ∈ ps, oddPrimeDivisors5911 p)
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

/-- Membership in the finite catalogue follows from the original cleared
equation, independently of the value or any assumed upper bound on a. -/
theorem prime_list_in_five_range {N k₀ a : Nat} {ps : List Nat}
    (hk : 1 ≤ k₀) (ha : k₀ ≤ a+1) (size : ps.length ≤ 5)
    (prime : ∀ p ∈ ps, oddPrimeDivisors5911 p) (sorted : ps.Pairwise (· < ·))
    (balance : (2^a+1)*numerator ps = 2^(a+1-k₀)*N*denominator ps) :
    (a,ps) ∈ fiveRange5911 N k₀ := by
  have pos : 0 < (2 : Nat)^(k₀-1) := Nat.pow_pos (by decide)
  have bound := exponent_le_residualMax pos size ((residual_dyadic_balance_iff hk ha).mp balance)
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  simp only [fiveSlice5911, if_pos ha, List.mem_map]
  exact ⟨ps, mem_successorSearch5911_of_balance (Nat.zero_lt_succ _) size
    (fun p h => accepted_odd_prime (prime p h)) sorted
    (successor_coprime_of_odd_prime_list ps prime sorted) balance, rfl⟩

/-- The sole possibility in the four specified parameter pairs. -/
theorem five_prime_list_classification {N k₀ a : Nat} {ps : List Nat}
    (pair : (N=41 ∧ k₀=6) ∨ (N=53 ∧ k₀=6) ∨ (N=31 ∧ k₀=5) ∨ (N=7 ∧ k₀=3))
    (ha : k₀ ≤ a+1) (size : ps.length ≤ 5)
    (prime : ∀ p ∈ ps, oddPrimeDivisors5911 p) (sorted : ps.Pairwise (· < ·))
    (balance : (2^a+1)*numerator ps = 2^(a+1-k₀)*N*denominator ps) :
    N=7 ∧ k₀=3 ∧ a=6 ∧ ps=[3,5,13] := by
  have hk : 1 ≤ k₀ := by omega
  have got := prime_list_in_five_range hk ha size prime sorted balance
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [five_range_41] at got
  · simp [five_range_53] at got
  · simp [five_range_31] at got
  · simpa [five_range_7] using got

end ResidualEffectiveBound
