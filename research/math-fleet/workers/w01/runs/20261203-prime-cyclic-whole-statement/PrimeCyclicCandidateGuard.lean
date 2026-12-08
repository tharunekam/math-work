import PrimeCyclicCandidate

/-!
Statement guard for the research candidate. See the verification record for its status.
-/

open scoped BigOperators

namespace PrimeCyclicCandidateGuard

noncomputable section

private def functional {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (∑ i, u i) * (∑ i, (u i) ^ 3) - (∑ i, (u i) ^ 2) ^ 2

/-- This type spells out the conjecture under the negation, including the constant's
position, both coefficient domains, the modulus restriction, and the cyclic sum. -/
theorem exactStatement :
    ¬ (∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, Nat.Prime N → 2 * n + 1 < N →
        ∀ (x : Fin (n + 1) → ℝ) (y : Fin N → ℝ),
          (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
            let z : Fin N → ℝ := fun k =>
              ∑ i : Fin (n + 1),
                x i * y ⟨(k.val + N - i.val) % N,
                  Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
            C * functional x * functional y ≤ functional z) :=
  _root_.PrimeCyclicCandidate.noLowerBound

end

end PrimeCyclicCandidateGuard
