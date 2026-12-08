import SevenGridNatural
import PositiveRectangle

namespace A154258.MaximumCommonPrime.Positive
open A154258.SevenGrid A154258.ShiftDifference

/-- The finite small-step certificate and the two parity certificates cover every positive step. -/
theorem no_seven_from_certificates (phases : BothPhasesExclude)
    (smallCase : ∀ {x d : ℕ}, 0 < d → d ≤ 30000000 →
      (∀ h : Fin 7, PositiveOff (x + h.val * d)) → False)
    {x d : ℕ} (positive : 0 < d) (rows : ∀ h : Fin 7, PositiveOff (x + h.val * d)) : False := by
  by_cases small : d ≤ 30000000
  · exact smallCase positive small rows
  choose s t bounds eq using (show ∀ i : Fin 7, ∃ a b,
    (2 ≤ a ∧ 2 ≤ b) ∧ shift a b = x + i.val * d from rows)
  exact no_large_natural_rows phases s t x d (by omega) eq

/-- Translating by a fixed prime turns seven claimed representations into seven positive shifts. -/
theorem shared_summand_implies_seven {p x d : ℕ}
    (rows : ∀ h : Fin 7, ∃ s t : ℕ, (2 ≤ s ∧ 2 ≤ t) ∧
      p + Nat.fib s + Nat.fib t ^ 2 = x + h.val * d) :
    ∀ h : Fin 7, PositiveOff ((x-p) + h.val * d) := by
  obtain ⟨a,b,_,first⟩ := rows 0
  have px : p ≤ x := by
    simp only [Fin.val_zero, zero_mul, add_zero] at first
    omega
  intro h
  obtain ⟨s,t,positive,eq⟩ := rows h
  exact ⟨s,t,positive,show Nat.fib s + Nat.fib t ^ 2 = _ by omega⟩

/-- Every odd prime actually occurs throughout a six-term progression of original representations. -/
theorem six_original_with_fixed_prime (p : ℕ) (prime : p.Prime) (odd : Odd p) (h : Fin 6) :
    ∃ s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = p+2+h.val := by
  have offsets : ∃ s t : ℕ, 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
      Nat.fib s + Nat.fib t ^ 2 = 2+h.val := by
    fin_cases h
    · exact ⟨2, 2, by decide⟩
    · exact ⟨3, 2, by decide⟩
    · exact ⟨4, 2, by decide⟩
    · exact ⟨2, 3, by decide⟩
    · exact ⟨5, 2, by decide⟩
    · exact ⟨4, 3, by decide⟩
  obtain ⟨s,t,hs,ht,parity,eq⟩ := offsets
  exact ⟨s,t,prime,odd,hs,ht,parity,by omega⟩

#print axioms no_seven_from_certificates
#print axioms shared_summand_implies_seven
#print axioms six_original_with_fixed_prime
end A154258.MaximumCommonPrime.Positive
