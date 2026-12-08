import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace Erdos132.ReflectedSpokeMoments

/-- The normalized squared distances from (x,y) to four unit pins
with coordinates (g+d,±u) and (g-d,±v). -/
def spokes (g d u v x y : ℝ) : Fin 4 → ℝ :=
  ![1 + x^2 + y^2 - 2 * ((g+d)*x + u*y),
    1 + x^2 + y^2 - 2 * ((g+d)*x - u*y),
    1 + x^2 + y^2 - 2 * ((g-d)*x + v*y),
    1 + x^2 + y^2 - 2 * ((g-d)*x - v*y)]

def average (g x y : ℝ) : ℝ := 1 + x^2 + y^2 - 2*g*x

theorem spoke_sum (g d u v x y : ℝ) :
    (∑ i, spokes g d u v x y i) = 4 * average g x y := by
  simp [Fin.sum_univ_succ, spokes, average] <;> ring

theorem centered_square_sum (g d u v x y : ℝ) :
    (∑ i, (spokes g d u v x y i - average g x y)^2) =
      16*d^2*x^2 + 8*(u^2+v^2)*y^2 := by
  simp [Fin.sum_univ_succ, spokes, average] <;> ring

/-- Every observer with the given unordered profile and a different
squared norm has the same abscissa and the same squared height. -/
theorem offcircle_coordinates {g d u v x y s t : ℝ}
    (hg : g ≠ 0) (huv : u^2 + v^2 ≠ 0)
    (e : Equiv.Perm (Fin 4))
    (he : ∀ i, spokes g d u v x y i = spokes g d u v s t (e i))
    (hoff : x^2+y^2 ≠ s^2+t^2) :
    (u^2+v^2-2*d^2 ≠ 0) ∧
    (u^2+v^2-2*d^2)*(x+s) = 2*g*(u^2+v^2) ∧
    y^2 - t^2 = (x-s)*(2*g-x-s) := by
  have hsum := Fintype.sum_equiv e (spokes g d u v x y) (spokes g d u v s t) he
  rw [spoke_sum, spoke_sum] at hsum
  have hm : average g x y = average g s t := by linarith
  have hs : (∑ i, (spokes g d u v x y i - average g x y)^2) =
      ∑ i, (spokes g d u v s t i - average g s t)^2 :=
    Fintype.sum_equiv e _ _ (fun i => by rw [he i, hm])
  rw [centered_square_sum, centered_square_sum] at hs
  have hy : y^2 - t^2 = (x-s)*(2*g-x-s) := by
    dsimp [average] at hm
    nlinarith [hm]
  have hxs : x-s ≠ 0 := by
    intro h
    have hx : x = s := sub_eq_zero.mp h
    have hz : y^2 - t^2 = 0 := by simpa [hx] using hy
    apply hoff
    rw [hx, sub_eq_zero.mp hz]
  have h2 : 2*d^2*(x^2-s^2) + (u^2+v^2)*(y^2-t^2) = 0 := by
    linear_combination hs / 8
  rw [hy] at h2
  have hprod : (x-s)*((u^2+v^2-2*d^2)*(x+s)-2*g*(u^2+v^2)) = 0 := by
    linear_combination -h2
  have hline := (mul_eq_zero.mp hprod).resolve_left hxs
  have hden : u^2+v^2-2*d^2 ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_sub, neg_eq_zero] at hline
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hg) huv) hline
  exact ⟨hden, sub_eq_zero.mp hline, hy⟩

#print axioms spoke_sum
#print axioms centered_square_sum
#print axioms offcircle_coordinates

end Erdos132.ReflectedSpokeMoments
