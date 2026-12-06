import W402ShardFinal

/-! The bounded two-defect conclusion from the unrestricted row classification. -/

namespace W402.Unrestricted

open SimpleGraph

theorem bounded_two_defects :
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
    3 ≤ Fintype.card W → Fintype.card W ≤ 21 → M.card ≤ 2 →
    (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
  intro W _ G _ M many cap few floor ordinary
  exact W402.Shard21.complete G M many cap few floor ordinary

#print axioms bounded_two_defects

end W402.Unrestricted
