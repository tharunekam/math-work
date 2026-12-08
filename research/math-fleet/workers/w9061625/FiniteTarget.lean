import OMAReductions.R_oeis_a239207_R1

open OMA.S_oeis_a239207

/-- Assemble the exact finite step from certified partition counts and prime witnesses. -/
theorem finite_from_witnesses (p q' k : Nat → Nat)
    (partition_counts : ∀ n, 1 < n → n ≤ 1000 → pt n = p n ∧ q n = q' n)
    (witnesses : ∀ n, 1 < n → n ≤ 1000 →
      0 < k n ∧ k n ≤ n ∧ (k n * p n * q' n * (p n - q' n) - 1).Prime) :
    OMA.R_oeis_a239207_R1.H1 := by
  intro n hn hlast
  obtain ⟨hp, hq⟩ := partition_counts n hn hlast
  obtain ⟨hk, hbound, hprime⟩ := witnesses n hn hlast
  exact ⟨k n, hk, hbound, by simpa only [r, hp, hq] using hprime⟩
