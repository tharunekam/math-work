import E128Session82f0.FullExplicit.Baseline.Cell0028
import E128Session82f0.FullExplicit.Vertices.Cell0028

/- Independent paired full-threshold leaf28 contract. These literal 33 rows
contain the twenty independent bounds beta=-16, the original heavy row,
and exactly twelve signed path rows beta equal to plus or minus 20. They do not cover the full tree.
The graph below is independently reconstructed from original Vega16 adjacency. -/
set_option autoImplicit false

namespace E128Expected82f0
open scoped BigOperators
open E128Session82f0.Compact

private def tab {α : Type} (xs : List α) : Fin xs.length → α := fun i => xs.get i

private def expectedRows : Fin 33 → Fin 13 → ℤ := tab [tab [(-1), (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0], tab [0, (-1), (-1), (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0], tab [0, 0, (-1), (-1), (-1), 0, 0, (-1), 0, (-1), 0, 0, 0], tab [0, 0, (-1), (-1), (-1), 0, 0, (-1), 0, 0, (-1), 0, 0], tab [0, 0, 0, (-1), (-1), (-1), 0, (-1), 0, 0, (-1), 0, 0], tab [0, 0, 0, 0, (-1), (-1), (-1), (-1), 0, 0, (-1), 0, 0], tab [0, 0, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, (-1), 0], tab [(-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0], tab [(-1), 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, (-1), 0], tab [0, 0, 0, 0, 0, (-1), (-1), 0, (-1), 0, 0, (-1), 0], tab [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0], tab [0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, (-1), 0], tab [(-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)], tab [0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, (-1)], tab [(-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1)], tab [(-1), 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, (-1)], tab [0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, (-1), 0, (-1)], tab [0, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, (-1), 0, (-1)], tab [0, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, (-1), 0, (-1)], tab [0, 0, 0, 0, 0, (-1), (-1), 0, (-1), 0, (-1), 0, (-1)], tab [1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], tab [0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0], tab [0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1], tab [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1], tab [0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1], tab [0, 0, (-1), (-1), (-1), 0, 0, (-1), 0, (-1), (-1), 0, 0], tab [0, 0, 0, (-1), (-1), (-1), (-1), 0, (-1), 0, (-1), 0, (-1)], tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1], tab [(-1), 0, 0, 0, 0, (-1), (-1), 0, (-1), 0, 0, (-1), (-1)], tab [0, (-1), (-1), (-1), (-1), 0, 0, 0, (-1), 0, (-1), 0, (-1)], tab [(-1), (-1), (-1), (-1), 0, 0, 0, 0, (-1), 0, (-1), 0, (-1)], tab [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1], tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0]]
private def expectedBetas : Fin 33 → ℤ := tab [(-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), 20, 20, 20, 20, 20, (-20), (-20), 20, (-20), (-20), (-20), 20, 20]
private def expectedAdj : Fin 13 → Fin 13 → ℤ := tab [tab [0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0], tab [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0], tab [0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0], tab [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0], tab [1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], tab [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], tab [0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], tab [1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], tab [0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0], tab [0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1], tab [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], tab [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1], tab [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0]]

theorem exact_type (w : Fin 13 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hrows : ∀ row : Fin 33,
      0 ≤ ∑ i : Fin 13, (((40 * expectedRows row i - expectedBetas row : ℤ) : ℝ) * w i)) :
    ∃ t : Fin 13 → ℝ,
      (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i : Fin 13, t i) = (∑ i : Fin 13, w i) / 2 ∧
      (∑ i : Fin 13, ∑ j : Fin 13, (expectedAdj i j : ℝ) * t i * t j) ≤
        (∑ i : Fin 13, w i)^2 / 25 := by
  have hs : E128Session82f0.FullExplicit.Baseline.Cell0028.literalSystem.Holds w := hrows
  rw [E128Session82f0.FullExplicit.Baseline.Cell0028.system_match] at hs
  exact E128Session82f0.FullExplicit.Baseline.Cell0028.sound w hw hs

theorem vertices_exact_type (w : Fin 13 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hrows : ∀ row : Fin 33,
      0 ≤ ∑ i : Fin 13, (((40 * expectedRows row i - expectedBetas row : ℤ) : ℝ) * w i)) :
    ∃ t : Fin 13 → ℝ,
      (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i : Fin 13, t i) = (∑ i : Fin 13, w i) / 2 ∧
      (∑ i : Fin 13, ∑ j : Fin 13, (expectedAdj i j : ℝ) * t i * t j) ≤
        (∑ i : Fin 13, w i)^2 / 25 := by
  have hs : E128Session82f0.FullExplicit.Vertices.Cell0028.literalSystem.Holds w := hrows
  rw [E128Session82f0.FullExplicit.Vertices.Cell0028.system_match] at hs
  exact E128Session82f0.FullExplicit.Vertices.Cell0028.sound w hw hs

end E128Expected82f0
