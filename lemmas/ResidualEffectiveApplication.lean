import Mathlib
import ResidualEffectiveConclusion

namespace ResidualCardinality

open ResidualEffectiveBound

/-- List representation preserving the cardinality and both Euler products. -/
theorem list_realization (S : Finset ℕ) : ∃ ps : List ℕ,
    ps.length = S.card ∧ denominator ps = ∏ p ∈ S, p ∧
    numerator ps = ∏ p ∈ S, (1+p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [denominator], by simp [numerator]⟩
  | @insert p S hp ih =>
    obtain ⟨ps,hlen,hden,hnum⟩ := ih
    refine ⟨p :: ps, ?_, ?_, ?_⟩
    · simp [hp, hlen]
    · simp [hp, denominator, hden]
    · simp [hp, numerator, hnum, Nat.add_comm]

/-- Uniform effective cutoff for the exact residual equation in R4.H1 and R4.H2. -/
theorem effective_finset_bound (a q j k₀ M : ℕ) (S : Finset ℕ)
    (hk : 1 ≤ k₀) (ha : k₀ ≤ a+1) (hcard : S.card ≤ M)
    (bal : (2^a+1) * (∏ p ∈ S, (1+p)) = 2^(a+1-k₀)*q^j*∏ p ∈ S, p) :
    2^a+1 ≤ cap M (q^j) := by
  obtain ⟨ps, hlen, hd, hn⟩ := list_realization S
  apply dyadic_bound a q j k₀ M ps hk ha (hlen.trans_le hcard)
  simpa only [hn, hd] using bal

end ResidualCardinality
