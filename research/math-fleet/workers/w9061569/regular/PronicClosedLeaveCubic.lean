import Mathlib

namespace Erdos552
open scoped BigOperators

/-- A closed leave matrix is nonnegative under the consecutive-degree and
binary off-diagonal codegree bounds. -/
theorem pronic_closed_leave_nonneg {ι : Type*} [DecidableEq ι]
    (B : ι → ι → ℤ) (d : ℤ)
    (hdiag : ∀ i, B i i ≤ d+1)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 1) :
    ∀ i j, 0 ≤ 1 + (if i = j then d else 0) - B i j := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [if_pos rfl]
    linarith only [hdiag i]
  · simp only [if_neg h]
    linarith only [hoff i j h]

/-- Every nonnegative square matrix has a nonnegative third trace. -/
theorem pronic_closed_leave_trace_cube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : ∀ i j, 0 ≤ Q i j) :
    0 ≤ Matrix.trace (Q*Q*Q) := by
  classical
  change 0 ≤ ∑ i, ((Q*Q)*Q) i i
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg ?_ (hQ j i)
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hQ i k) (hQ k j))

/-- Exact pronic shifts for the two additional roots. Here c=b+1. -/
theorem pronic_closed_leave_shift (h a c : ℝ) :
    h*(h+1)-(h+a)^2 = (1-2*a)*h-a^2 ∧
    h*(h+1)-(-h+c-1)^2 = (2*c-1)*h-(c-1)^2 := by
  constructor <;> ring

/-- The bulk difference is eliminated by the limiting zero adjacency trace. -/
theorem pronic_closed_leave_balance (a c p q u v : ℝ)
    (htrace : u+p=v+q) (hbal : a*p=c*q) :
    u-v+p*(1-2*a)^3+q*(2*c-1)^3 =
      -(a*p)*(a-c)*(8*(a+c)-12) := by
  calc
    _ = p*((1-2*a)^3-1)+q*((2*c-1)^3+1) := by
      linarith only [htrace]
    _ = -(a*p)*(8*a^2-12*a+6)+(c*q)*(8*c^2-12*c+6) := by ring
    _ = -(a*p)*(a-c)*(8*(a+c)-12) := by
      rw [← hbal]
      ring

/-- The signed fifth moment gives a≥c; the closed leave cubic gives a≤c. -/
theorem pronic_closed_leave_equal_shifts (a c p q u v : ℝ)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hp : 0 < p)
    (htrace : u+p=v+q) (hbal : a*p=c*q)
    (horder : c ≤ a)
    (hpos : 0 ≤ u-v+p*(1-2*a)^3+q*(2*c-1)^3) :
    a=c := by
  rw [pronic_closed_leave_balance a c p q u v htrace hbal] at hpos
  rcases lt_or_eq_of_le horder with hlt | heq
  · have hfac : 0 < 8*(a+c)-12 := by linarith
    have hap : 0 < a*p := mul_pos (by linarith) hp
    have hneg : -(a*p)*(a-c)*(8*(a+c)-12) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hap)
        (sub_pos.mpr hlt)) hfac
    exact False.elim ((not_lt_of_ge hpos) hneg)
  · exact heq.symm

/-- Equal integral shifts force an odd trace for the smaller pair. -/
theorem pronic_closed_leave_odd_trace (a c t : ℤ)
    (heq : a=c) (ht : t=a+c-1) : t % 2 = 1 := by omega

end Erdos552

#print axioms Erdos552.pronic_closed_leave_nonneg
#print axioms Erdos552.pronic_closed_leave_trace_cube
#print axioms Erdos552.pronic_closed_leave_shift
#print axioms Erdos552.pronic_closed_leave_balance
#print axioms Erdos552.pronic_closed_leave_equal_shifts
#print axioms Erdos552.pronic_closed_leave_odd_trace
