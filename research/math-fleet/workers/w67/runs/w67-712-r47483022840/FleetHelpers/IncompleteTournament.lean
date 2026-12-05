import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FleetHelpers.IncompleteTournament

open Finset

variable {I : Type*} [Fintype I]

/-- The deficit for a partially oriented weighted pattern, with omitted pair
mass `u` and outgoing mass `o`. A missing double pattern contributes at
each of its two endpoints in the balance hypothesis. -/
theorem gap (x o u : I → ℝ) (D : ℝ)
    (mass : ∑ i, x i = 1)
    (balance : 2*(∑ i, x i*o i) = 1-(∑ i, x i^2)-(∑ i, x i*u i))
    (score : D ≤ 1-(∑ i, x i^3)-3*(∑ i, x i*o i^2)-3*(∑ i, x i^2*u i)) :
    (∑ i, x i*(3*(o i-1/3)^2+(1/3-x i)*(2/3-x i-3*u i))) ≤ 5/9-D := by
  have point (i : I) :
      x i*(3*(o i-1/3)^2+(1/3-x i)*(2/3-x i-3*u i)) =
      x i^3+3*(x i*o i^2)+3*(x i^2*u i)+(5/9)*x i-
        (2*(x i*o i)+x i^2+x i*u i) := by ring
  have total := congrArg (fun f : I → ℝ => ∑ i, f i) (funext point)
  dsimp only at total
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,mass,mul_one] at total
  linarith only [balance,score,total]

/-- Local missing mass may be positive, and may vary by color. -/
theorem upper (x o u : I → ℝ) (D : ℝ)
    (nn : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = 1)
    (balance : 2*(∑ i, x i*o i) = 1-(∑ i, x i^2)-(∑ i, x i*u i))
    (score : D ≤ 1-(∑ i, x i^3)-3*(∑ i, x i*o i^2)-3*(∑ i, x i^2*u i))
    (small : ∀ i, 0 < x i → x i ≤ 1/3)
    (missing : ∀ i, 0 < x i → x i+3*u i ≤ 2/3) : D ≤ 5/9 := by
  have nonneg (i : I) : 0 ≤ x i*(3*(o i-1/3)^2+(1/3-x i)*(2/3-x i-3*u i)) := by
    rcases eq_or_lt_of_le (nn i) with h | h
    · rw [← h,zero_mul]
    · have first := sub_nonneg.mpr (small i h)
      have second : 0 ≤ 2/3-x i-3*u i := by linarith only [missing i h]
      exact mul_nonneg (nn i)
        (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg first second))
  have positive := sum_nonneg (s := (univ : Finset I)) (fun i _ => nonneg i)
  linarith only [positive,gap x o u D mass balance score]

/-- A score above five ninths and no atom above one third force a positive
color with more than one ninth of missing pair partners by mass. -/
theorem large_missing (x o u : I → ℝ) (D : ℝ)
    (nn : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = 1)
    (balance : 2*(∑ i, x i*o i) = 1-(∑ i, x i^2)-(∑ i, x i*u i))
    (score : D ≤ 1-(∑ i, x i^3)-3*(∑ i, x i*o i^2)-3*(∑ i, x i^2*u i))
    (small : ∀ i, 0 < x i → x i ≤ 1/3) (above : 5/9 < D) :
    ∃ i, 0 < x i ∧ (2/3-x i)/3 < u i ∧ 1/9 < u i := by
  by_contra! h
  have missing (i : I) (hi : 0 < x i) : x i+3*u i ≤ 2/3 := by
    by_contra! fail
    have big : (2/3-x i)/3 < u i := by linarith only [fail]
    have more : 1/9 < u i := by linarith only [fail,small i hi]
    exact (not_lt_of_ge (h i hi big)) more
  exact (not_lt_of_ge (upper x o u D nn mass balance score small missing)) above

#print axioms gap
#print axioms upper
#print axioms large_missing
end FleetHelpers.IncompleteTournament
