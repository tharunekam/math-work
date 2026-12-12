import E128Session82f0.Compact.Tree

/- Independent exact helper contract. This proves generic checked-tree
soundness only; it does not assert existence of a checked concrete tree. -/
set_option autoImplicit false

namespace E128Expected82f0
open scoped BigOperators
open E128Session82f0.Compact

/-- Row normalization and the full half-weight conclusion are literal.
CheckTree remains the explicitly required premise for the supplied tree. -/
theorem exact_type (r : ℕ) (tree : ProofTree r) (s : LinearSystem r) (g : Graph)
    (hchecked : CheckTree s g tree)
    (w : Fin 13 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hrows : ∀ row : Fin r,
      0 ≤ ∑ i : Fin 13, (((40 * s.row row i - s.beta row : ℤ) : ℝ) * w i)) :
    ∃ t : Fin 13 → ℝ,
      (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i : Fin 13, t i) = (∑ i : Fin 13, w i) / 2 ∧
      (∑ i : Fin 13, ∑ j : Fin 13, (g.adj i j : ℝ) * t i * t j) ≤
        (∑ i : Fin 13, w i)^2 / 25 := by
  have hs : s.Holds w := by
    intro row
    exact hrows row
  exact E128Session82f0.Compact.tree_sound tree s g hchecked w hw hs

end E128Expected82f0
