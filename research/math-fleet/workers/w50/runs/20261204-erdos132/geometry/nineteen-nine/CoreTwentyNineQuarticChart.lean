import CoreTwentyNineQuartic

namespace Erdos132.CoreTwentyNineQuarticChart

open Erdos132.PlanarGram Erdos132.ReflectedPattern
open Erdos132.CoreTwentyNineQuartic

def word : Nat := 0x6651b616e3281000

noncomputable def palette (t : ℝ) : Fin 7 → ℝ :=
  ![t, (1+t-19*t^2+37*t^3)/4, (3-18*t+75*t^2-74*t^3)/2,
    3*t, (-1+7*t-19*t^2+37*t^3)/2, (-7+59*t-131*t^2+111*t^3)/4, 1]

/-- Every physical realization of the second seven-site word has the
displayed quartic spectrum at a positive squared-distance scale. -/
theorem normalized (p : Fin 7 → Plane) (hp : Function.Injective p)
    (x : Fin 7 → ℝ) (hx : Function.Injective x)
    (measured : ∀ i j, i < j → sqDist (p i) (p j) =
      x (colour (k := 7) word i j)) :
    ∃ scale t : ℝ, 0 < scale ∧ 1-8*t+30*t^2-56*t^3+37*t^4 = 0 ∧
      ∀ i : Fin 7, x i = scale * palette t i := by
  have h1 := Length1.forced p hp x hx measured
  have h2 := Length2.forced p hp x hx measured
  have h3 := Length3.forced p hp x hx measured
  have h4 := Length4.forced p hp x hx measured
  have h5 := Length5.forced p hp x hx measured
  have h6 := Quartic.forced p hp x hx measured
  have positive : 0 < x 6 := by
    have edge := measured (5 : Fin 7) (6 : Fin 7) (by decide)
    change sqDist (p 5) (p 6) = x 6 at edge
    rw [← edge]
    change 0 < dist (p 5) (p 6) ^ 2
    have distance := dist_pos.mpr (hp.ne (by decide : (5 : Fin 7) ≠ 6))
    nlinarith
  have nonzero := ne_of_gt positive
  have denominator2 : (2 : ℝ) * (x 6)^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 nonzero)
  have denominator4 : (4 : ℝ) * (x 6)^2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 nonzero)
  have length1 : x 1 = ((x 6)^3 + x 0*(x 6)^2 - 19*(x 0)^2*x 6 + 37*(x 0)^3) /
      (4*(x 6)^2) := by
    apply (eq_div_iff denominator4).mpr
    linear_combination h1
  have length2 : x 2 = (3*(x 6)^3 - 18*x 0*(x 6)^2 + 75*(x 0)^2*x 6 - 74*(x 0)^3) /
      (2*(x 6)^2) := by
    apply (eq_div_iff denominator2).mpr
    linear_combination h2
  have length3 : x 3 = 3*x 0 := by
    linear_combination h3
  have length4 : x 4 = (-(x 6)^3 + 7*x 0*(x 6)^2 - 19*(x 0)^2*x 6 + 37*(x 0)^3) /
      (2*(x 6)^2) := by
    apply (eq_div_iff denominator2).mpr
    linear_combination h4
  have length5 : x 5 = (-7*(x 6)^3 + 59*x 0*(x 6)^2 - 131*(x 0)^2*x 6 + 111*(x 0)^3) /
      (4*(x 6)^2) := by
    apply (eq_div_iff denominator4).mpr
    linear_combination h5
  have homogeneous : (x 6)^4 - 8*x 0*(x 6)^3 + 30*(x 0)^2*(x 6)^2 -
      56*(x 0)^3*x 6 + 37*(x 0)^4 = 0 := by
    linear_combination h6
  have root : 1-8*(x 0/x 6)+30*(x 0/x 6)^2-56*(x 0/x 6)^3+37*(x 0/x 6)^4 = 0 := by
    calc
      1-8*(x 0/x 6)+30*(x 0/x 6)^2-56*(x 0/x 6)^3+37*(x 0/x 6)^4 =
          ((x 6)^4 - 8*x 0*(x 6)^3 + 30*(x 0)^2*(x 6)^2 -
            56*(x 0)^3*x 6 + 37*(x 0)^4) / (x 6)^4 := by
        field_simp [nonzero] <;> ring
      _ = 0 := by rw [homogeneous]; simp
  refine ⟨x 6, x 0/x 6, positive, root, ?_⟩
  intro i
  fin_cases i
  · dsimp [palette]
    field_simp [nonzero] <;> ring
  · dsimp [palette]
    rw [length1]
    field_simp [nonzero] <;> ring
  · dsimp [palette]
    rw [length2]
    field_simp [nonzero] <;> ring
  · dsimp [palette]
    rw [length3]
    field_simp [nonzero] <;> ring
  · dsimp [palette]
    rw [length4]
    field_simp [nonzero] <;> ring
  · dsimp [palette]
    rw [length5]
    field_simp [nonzero] <;> ring
  · simp [palette]

end Erdos132.CoreTwentyNineQuarticChart

#print axioms Erdos132.CoreTwentyNineQuarticChart.normalized
