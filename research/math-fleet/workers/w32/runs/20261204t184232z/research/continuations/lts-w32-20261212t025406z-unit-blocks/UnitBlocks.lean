import FormalConjectures.ErdosProblems.«661»

namespace Fleet661ScopedUnitBlocks

/-- Product of Gaussian coordinates multiplies squared norm. -/
theorem gaussianNormProduct (a b c d : ℤ) :
    (a*c-b*d)^2+(a*d+b*c)^2=(a^2+b^2)*(c^2+d^2) := by
  ring

/-- Clearing one unit denominator leaves the exact lower-row residual. -/
theorem clearedUnitDifference (x y p a b c d : ℤ) :
    let q := x^2+y^2
    (p*(x^2-y^2)+q*a)^2+(2*p*x*y+q*b)^2-
      ((p*(x^2-y^2)+q*c)^2+(2*p*x*y+q*d)^2) =
      q*(q*(a^2+b^2-c^2-d^2)+2*p*((x^2-y^2)*(a-c)+2*x*y*(b-d))) := by
  dsimp
  ring

/-- Compare the actual upper-row norm with a lower-only displacement. -/
theorem clearedUnitVsLower (x y p a b c d : ℤ) :
    let q := x^2+y^2
    (p*(x^2-y^2)+q*a)^2+(2*p*x*y+q*b)^2-
      ((q*c)^2+(q*d)^2) =
      q*(q*(p^2+a^2+b^2-c^2-d^2)+2*p*((x^2-y^2)*a+2*x*y*b)) := by
  dsimp
  ring

/-- Divisibility of both Gaussian projections implies norm divisibility. -/
theorem projectionNormDvd (x y a b q k l : ℤ)
    (hq : q=x^2+y^2) (hn : q≠0)
    (h1 : x*a+y*b=q*k) (h2 : x*b-y*a=q*l) :
    q ∣ a^2+b^2 := by
  refine ⟨k^2+l^2, ?_⟩
  have h : q*(a^2+b^2)=q*(q*(k^2+l^2)) := by
    calc
      q*(a^2+b^2) = (x*a+y*b)^2+(x*b-y*a)^2 := by rw [hq]; ring
      _ = q*(q*(k^2+l^2)) := by rw [h1,h2]; ring
  exact mul_left_cancel₀ hn h

/-- A nonnegative multiple strictly below its positive divisor is zero. -/
theorem smallNormMultiple (q m k : ℤ) (hq : 0 < q)
    (hm : 0 ≤ m) (hsmall : m < q) (h : m = q * k) : m = 0 := by
  by_cases hk : k ≤ 0
  · have hz : q * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq) hk
    omega
  · have hk' : 1 ≤ k := by omega
    have hz : q * 1 ≤ q * k := mul_le_mul_of_nonneg_left hk' (le_of_lt hq)
    omega

end Fleet661ScopedUnitBlocks
