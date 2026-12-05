import TailEndpoint
import ModelFields

namespace OMA.W95.SimplePart

/-- The quantitative bound on the product over the as-yet-unseen simple primes. -/
abbrev RemainderPredicate (C : OMA.W95.SimplePart 167772161) : Prop :=
  ∀ P : Finset ℕ, P ⊆ C.primes → ∀ M : ℚ, 0 < M →
    2*M ≤ (167772161:ℚ)^2 → (∀ x ∈ C.primes \ P, M < (x:ℚ)) →
    2*((roots P).card:ℚ)+12 < M →
    (∏ x ∈ C.primes \ P, (1+1/(x:ℚ))) ≤ M/(M-(2*((roots P).card:ℚ)+12))

theorem complete_model (C : OMA.W95.SimplePart 167772161)
    (tailBound : RemainderPredicate C) : Phantom167.Model (State C) where
  over := state_over
  tail := state_tail tailBound
  step := state_step
  advance := state_advance

/-- For any root certificate accepted by the checker and proved remainder estimate,
the exact exceptional prime H3 follows. -/
theorem no_exceptional167
    (tailBound : ∀ C : OMA.W95.SimplePart 167772161, RemainderPredicate C)
    (cert : Phantom167.Cert) (verified : Phantom167.check cert [] 1 1 3 = true) :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 167772161) →
      padicValNat 2 (padicValNat 2 n) = 23 → False := by
  intro n hn huniq ht
  obtain ⟨C, _, _⟩ := OMA.W95.exists_simplePart hn huniq ht
  exact Phantom167.check_sound (complete_model C (tailBound C)) cert (state_start C) verified

end OMA.W95.SimplePart

#print axioms OMA.W95.SimplePart.no_exceptional167
