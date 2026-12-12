import E128Session82f0.FullExplicit.Baseline.Cell0029
import E128Session82f0.FullExplicit.Assemble

/- Independent literal full-threshold sibling contract. Every branch row is
retained for a child; the parent retains precisely the eleven common rows.
No full tree or donor theorem is asserted. -/
set_option autoImplicit false
namespace E128Expected82f0
open scoped BigOperators
open E128Session82f0.Compact
private def tab {α : Type} (xs : List α) : Fin xs.length → α := fun i => xs.get i
private def expectedRows : Fin 33 → Fin 13 → ℤ := tab [tab [(-1), (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0], tab [0, (-1), (-1), (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0], tab [0, 0, (-1), (-1), (-1), 0, 0, (-1), 0, (-1), 0, 0, 0], tab [0, 0, (-1), (-1), (-1), 0, 0, (-1), 0, 0, (-1), 0, 0], tab [0, 0, 0, (-1), (-1), (-1), 0, (-1), 0, 0, (-1), 0, 0], tab [0, 0, 0, 0, (-1), (-1), (-1), (-1), 0, 0, (-1), 0, 0], tab [0, 0, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, (-1), 0], tab [(-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0], tab [(-1), 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, (-1), 0], tab [0, 0, 0, 0, 0, (-1), (-1), 0, (-1), 0, 0, (-1), 0], tab [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0], tab [0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, (-1), 0], tab [(-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)], tab [0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, (-1)], tab [(-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1)], tab [(-1), 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, (-1)], tab [0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, (-1), 0, (-1)], tab [0, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, (-1), 0, (-1)], tab [0, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, (-1), 0, (-1)], tab [0, 0, 0, 0, 0, (-1), (-1), 0, (-1), 0, (-1), 0, (-1)], tab [1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], tab [0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0], tab [0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1], tab [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1], tab [0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1], tab [0, 0, (-1), (-1), (-1), 0, 0, (-1), 0, (-1), (-1), 0, 0], tab [0, 0, 0, (-1), (-1), (-1), (-1), 0, (-1), 0, (-1), 0, (-1)], tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1], tab [(-1), 0, 0, 0, 0, (-1), (-1), 0, (-1), 0, 0, (-1), (-1)], tab [0, (-1), (-1), (-1), (-1), 0, 0, 0, (-1), 0, (-1), 0, (-1)], tab [(-1), (-1), (-1), (-1), 0, 0, 0, 0, (-1), 0, (-1), 0, (-1)], tab [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1], tab [0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), 0, (-1), (-1), 0]]
private def expectedBetas : Fin 33 → ℤ := tab [(-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), 20, 20, 20, 20, 20, (-20), (-20), 20, (-20), (-20), (-20), 20, (-20)]
private def expectedAdj : Fin 13 → Fin 13 → ℤ := tab [tab [0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0], tab [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0], tab [0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0], tab [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0], tab [1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], tab [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], tab [0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], tab [1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], tab [0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0], tab [0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1], tab [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], tab [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1], tab [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0]]

theorem exact_type (w : Fin 13 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hrows : ∀ row : Fin 33,
      0 ≤ ∑ i : Fin 13, (((40 * expectedRows row i - expectedBetas row : ℤ) : ℝ) * w i)) :
    ∃ t : Fin 13 → ℝ,
      (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i : Fin 13, t i) = (∑ i : Fin 13, w i) / 2 ∧
      (∑ i : Fin 13, ∑ j : Fin 13, (expectedAdj i j : ℝ) * t i * t j) ≤
        (∑ i : Fin 13, w i)^2 / 25 := by
  have hs : E128Session82f0.FullExplicit.Baseline.Cell0029.literalSystem.Holds w := hrows
  rw [E128Session82f0.FullExplicit.Baseline.Cell0029.system_match] at hs
  exact E128Session82f0.FullExplicit.Baseline.Cell0029.sound w hw hs

private def literalHolds {r : ℕ} (s : LinearSystem r) (w : Fin 13 → ℝ) : Prop :=
  ∀ row : Fin r,
    0 ≤ ∑ i : Fin 13, (((40 * s.row row i - s.beta row : ℤ) : ℝ) * w i)

private def literalGood (g : Graph) (w : Fin 13 → ℝ) : Prop :=
  ∃ t : Fin 13 → ℝ,
    (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
    (∑ i : Fin 13, t i) = (∑ i : Fin 13, w i) / 2 ∧
    (∑ i : Fin 13, ∑ j : Fin 13, (g.adj i j : ℝ) * t i * t j) ≤
      (∑ i : Fin 13, w i)^2 / 25

theorem split_exact_type (r : ℕ) (s : LinearSystem r) (a : Fin 13 → ℤ) (b : ℤ)
    (g : Graph)
    (hge : ∀ w : Fin 13 → ℝ, (∀ i, 0 ≤ w i) →
      literalHolds (s.append a b) w → literalGood g w)
    (hle : ∀ w : Fin 13 → ℝ, (∀ i, 0 ≤ w i) →
      literalHolds (s.append (fun i => -a i) (-b)) w → literalGood g w) :
    ∀ w : Fin 13 → ℝ, (∀ i, 0 ≤ w i) → literalHolds s w → literalGood g w := by
  exact E128Session82f0.FullExplicit.split_sound s a b g hge hle

end E128Expected82f0
