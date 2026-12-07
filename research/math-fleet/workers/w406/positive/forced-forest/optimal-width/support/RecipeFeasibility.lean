import MathFleet.W406.TokenConservation

/-! A static criterion for the arithmetic histories in TheBarLab's registered
prime-43 recurrence. W43, W36 and W114 supplied the original search data.
The three scalar or support budgets can be checked on the entire word. -/
open Finset
namespace MathFleet.W406.RegisteredEndpoint
open MathFleet.W406.PredecessorSupport

/-- A word in decreasing order, with a prime and its exact multiplicative
recipe at every position. Adjacent admissible primes differ by at least two. -/
inductive RecipeWord : List ℕ → Prop
  | nil : RecipeWord []
  | cons {p : ℕ} {ps : List ℕ} (tail : RecipeWord ps) (prime : p.Prime)
      (above : ps.headD 43 < p) (gap : ∀ r ∈ ps, r+1 < p)
      (recipe : 2^(twos (p+1)) * 3^(threes p) * (∏ r ∈ removed p, r) = p+1) :
      RecipeWord (p :: ps)

structure Available (ps : List ℕ) : Prop where
  length : ps.length ≤ 46
  threes : threeCharges ps ≤ 2
  tokens : ∀ q : ℕ, q.Prime → 3 < q →
    consumed q ps ≤ token start.support q + produced q ps

private theorem run_bounds {s : Position} {ps : List ℕ} (h : Run s ps) :
    43 ≤ s.floor ∧ s.floor = ps.headD 43 ∧
      ∀ r ∈ ps, r ≤ s.floor ∧ r%2 = 1 := by
  induction h with
  | root => exact ⟨le_rfl, rfl, by simp⟩
  | @step s ps p k j U prefix prime above fuel available sub factor ih =>
    obtain ⟨bound, _, past⟩ := ih
    have large : 43 < p := lt_of_le_of_lt bound above
    have odd : p%2 = 1 := by
      by_contra bad
      have divides : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp divides
      omega
    refine ⟨large.le, rfl, ?_⟩
    intro r hr
    change r ≤ p ∧ r%2 = 1
    rcases List.mem_cons.mp hr with rfl | before
    · exact ⟨le_rfl, odd⟩
    · exact ⟨(past r before).1.trans above.le, (past r before).2⟩

private theorem word_of_run {s : Position} {ps : List ℕ} (h : Run s ps) :
    RecipeWord ps := by
  induction h with
  | root => exact .nil
  | @step s ps p k j U prefix prime above fuel available sub factor ih =>
    obtain ⟨lower, head, previous⟩ := run_bounds prefix
    have large : 43 < p := lt_of_le_of_lt lower above
    have odd : p%2 = 1 := by
      by_contra bad
      have divides : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp divides
      omega
    have factors : ∀ r ∈ U, r.Prime ∧ 3 < r := fun r hr => prefix.support_factors r (sub hr)
    obtain ⟨two, three, _⟩ := scalar_decode (available.trans prefix.threes_le_two) factors factor
    have rem := removed_eq factors factor
    refine .cons ih prime (by simpa only [← head] using above) ?_ ?_
    · intro r hr
      obtain ⟨bound, earlierOdd⟩ := previous r hr
      omega
    · simpa only [two, three, rem] using factor

private theorem consumed_before {p : ℕ} {ps : List ℕ} (gap : ∀ r ∈ ps, r+1 < p) :
    consumed p ps = 0 := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    have notDivides : ¬ p ∣ r+1 := fun h =>
      (Nat.not_le_of_lt (gap r (by simp))) (Nat.le_of_dvd (by omega) h)
    have tail := ih (fun t ht => gap t (List.mem_cons_of_mem _ ht))
    simp [consumed, notDivides, tail]

private theorem available_tail {p : ℕ} {ps : List ℕ}
    (gap : ∀ r ∈ ps, r+1 < p) (h : Available (p :: ps)) : Available ps := by
  obtain ⟨count, budget, tokens⟩ := h
  change ps.length+1 ≤ 46 at count
  change threes p + threeCharges ps ≤ 2 at budget
  refine ⟨by omega, by omega, ?_⟩
  intro q prime large
  by_cases eq : q = p
  · subst q
    rw [consumed_before gap]
    exact Nat.zero_le _
  · have used := tokens q prime large
    simp only [produced, if_neg eq, zero_add, consumed] at used
    omega

private theorem run_of_word {ps : List ℕ} (word : RecipeWord ps)
    (h : Available ps) : ∃ s, Run s ps := by
  induction word with
  | nil => exact ⟨start, .root⟩
  | @cons p ps word prime above gap recipe ih =>
    obtain ⟨s, prefix⟩ := ih (available_tail gap h)
    obtain ⟨budget, _, count⟩ := prefix.exponent_budget
    obtain ⟨_, floorEq, _⟩ := run_bounds prefix
    obtain ⟨length, threesBound, tokens⟩ := h
    change ps.length+1 ≤ 46 at length
    change threes p + threeCharges ps ≤ 2 at threesBound
    apply Exists.intro (next s p (twos (p+1)) (threes p) (removed p))
    refine .step prefix prime (by simpa only [floorEq] using above) (by omega) (by omega) ?_ recipe
    intro q hq
    obtain ⟨member, large⟩ := Finset.mem_filter.mp hq
    obtain ⟨qPrime, divides⟩ := (Nat.mem_primeFactors_of_ne_zero (by omega : p+1 ≠ 0)).mp member
    have distinct : q ≠ p := by
      rintro rfl
      have one : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr divides
      have eq := Nat.dvd_one.mp one
      omega
    have balance := prefix.token_balance qPrime large
    have enough := tokens q qPrime large
    simp only [consumed, if_pos divides, produced, if_neg distinct, zero_add] at enough
    by_contra missing
    have zero : token s.support q = 0 := if_neg missing
    rw [zero, zero_add] at balance
    omega

/-- A list is an arithmetic history exactly when it consists of ordered
prime recipes and its three whole-word budgets are respected. -/
theorem run_iff_word {ps : List ℕ} :
    (∃ s, Run s ps) ↔ RecipeWord ps ∧ Available ps := by
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨budget, _, count⟩ := h.exponent_budget
    refine ⟨word_of_run h, ⟨by omega, by omega, ?_⟩⟩
    intro q prime large
    have balanced := h.token_balance prime large
    omega
  · rintro ⟨word, budget⟩
    exact run_of_word word budget

#print axioms run_iff_word
end MathFleet.W406.RegisteredEndpoint
