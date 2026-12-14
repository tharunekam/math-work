import E128Session1a4f.Compact.Tree

set_option autoImplicit false

namespace E128Expected1a4f
open scoped BigOperators
open E128Session1a4f.Compact

theorem exact_type {r : ℕ} (tree : ProofTree r) :
    ∀ (s : LinearSystem r) (g : Graph), CheckTree s g tree →
      ∀ (w : Fin 14 → ℝ), (∀ i, 0 ≤ w i) →
        (∀ j, 0 ≤ ∑ i : Fin 14, ((40 * s.row j i - s.beta j : ℤ) : ℝ) * w i) →
      ∃ t : Fin 14 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
        (∑ i, t i) = (∑ i, w i) / 2 ∧
        (∑ i, ∑ j, (g.adj i j : ℝ) * t i * t j) ≤ (∑ i, w i)^2 / 25 := by
  intro s g hc w hw hs
  exact tree_sound tree s g hc w hw hs

end E128Expected1a4f
