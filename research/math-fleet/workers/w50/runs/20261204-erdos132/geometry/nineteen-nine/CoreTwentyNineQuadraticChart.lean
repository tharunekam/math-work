import CoreTwentyNineQuadratic

namespace Erdos132.CoreTwentyNineQuadraticChart

open Erdos132.PlanarGram Erdos132.ReflectedPattern
open Erdos132.CoreTwentyNineQuadratic

def word : Nat := 0x6449b61663281000

noncomputable def palette (t : ℝ) : Fin 7 → ℝ :=
  ![t, 3*t, (1-t)/3, (-1+8*t)/3, -1+9*t, 11*t/3, 1]

/-- Every physical realization of this seven-site observer word has the
displayed quadratic spectrum at a positive common squared-distance scale. -/
theorem normalized (p : Fin 7 → Plane) (hp : Function.Injective p)
    (x : Fin 7 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 7) word i j)) :
    ∃ scale t : ℝ, 0 < scale ∧ 1 - 9*t + 12*t^2 = 0 ∧
      ∀ i : Fin 7, x i = scale * palette t i := by
  have h1 := Length1.forced p hp x hx measured
  have h2 := Length2.forced p hp x hx measured
  have h3 := Length3.forced p hp x hx measured
  have h4 := Length4.forced p hp x hx measured
  have h5 := Length5.forced p hp x hx measured
  have h6 := Quadratic.forced p hp x hx measured
  have positive : 0 < x 6 := by
    have edge := measured (5 : Fin 7) (6 : Fin 7) (by decide)
    change sqDist (p 5) (p 6) = x 6 at edge
    rw [← edge]
    change 0 < dist (p 5) (p 6) ^ 2
    have distance := dist_pos.mpr (hp.ne (by decide : (5 : Fin 7) ≠ 6))
    nlinarith
  have root : 1 - 9*(x 0 / x 6) + 12*(x 0 / x 6)^2 = 0 := by
    field_simp [ne_of_gt positive] <;> nlinarith [h6]
  refine ⟨x 6, x 0 / x 6, positive, root, ?_⟩
  intro i
  fin_cases i <;> dsimp [palette] <;> field_simp [ne_of_gt positive] <;>
    nlinarith [h1, h2, h3, h4, h5]

end Erdos132.CoreTwentyNineQuadraticChart

#print axioms Erdos132.CoreTwentyNineQuadraticChart.normalized
