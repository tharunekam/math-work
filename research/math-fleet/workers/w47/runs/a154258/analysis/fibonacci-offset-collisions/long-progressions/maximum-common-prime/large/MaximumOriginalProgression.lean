import MaximumPositiveProgression
import SixInfiniteFamilies

namespace A154258.MaximumCommonPrime.Positive

/-- The lengths of positive-step progressions among the positive Fibonacci-plus-square shifts. -/
def positiveLengths : Set ℕ :=
  {n | ∃ x d : ℕ, 0 < d ∧ ∀ i : Fin n, PositiveOff (x + i.val * d)}

/-- The lengths attainable with the same odd prime in every original representation. -/
def originalLengths (p : ℕ) : Set ℕ :=
  {n | ∃ x d : ℕ, 0 < d ∧ ∀ i : Fin n, ∃ s t : ℕ,
    p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
      p + Nat.fib s + Nat.fib t ^ 2 = x + i.val * d}

theorem maximum_positive_length : IsGreatest positiveLengths 6 := by
  constructor
  · exact ⟨2, 1, by decide, fun i => by simpa using six_consecutive i⟩
  · intro n hn
    obtain ⟨x,d,pos,rows⟩ := hn
    by_contra! seven
    apply no_seven (x := x) pos
    intro i
    have hi := i.isLt
    exact rows ⟨i.val, by omega⟩

theorem original_length_le_six {p n : ℕ} (hn : n ∈ originalLengths p) : n ≤ 6 := by
  obtain ⟨x,d,pos,rows⟩ := hn
  by_contra! seven
  apply no_seven_with_fixed_summand p x d pos
  intro i
  have hi := i.isLt
  obtain ⟨s,t,_,_,hs,ht,_,eq⟩ := rows ⟨i.val,by omega⟩
  exact ⟨s,t,⟨by omega,by omega⟩,eq⟩

/-- For each odd prime, six is attained and every positive-step progression has length at most six. -/
theorem maximum_original_length (p : ℕ) (prime : p.Prime) (odd : Odd p) :
    IsGreatest (originalLengths p) 6 := by
  constructor
  · exact ⟨p+2,1,by decide,fun i => by simpa using six_original_with_fixed_prime p prime odd i⟩
  · intro n hn
    exact original_length_le_six hn

theorem maximum_common_odd_prime_length :
    IsGreatest {n : ℕ | ∃ p : ℕ, p.Prime ∧ Odd p ∧ n ∈ originalLengths p} 6 := by
  constructor
  · exact ⟨3,by decide,by decide,(maximum_original_length 3 (by decide) (by decide)).1⟩
  · rintro n ⟨p,_,_,hn⟩
    exact original_length_le_six hn

#print axioms maximum_positive_length
#print axioms original_length_le_six
#print axioms maximum_original_length
#print axioms maximum_common_odd_prime_length
#print axioms A154258.MaximumCommonPrime.six_genuine

end A154258.MaximumCommonPrime.Positive
