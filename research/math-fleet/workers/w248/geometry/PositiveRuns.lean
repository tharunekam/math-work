import Init

namespace CayleyGrowth.PositiveRuns

/-- Numerator and positive denominator of the continued-fraction tail. -/
structure Column where
  den : Nat
  num : Nat
deriving Repr, DecidableEq

def advance (k : Nat) (x : Column) : Column :=
  ⟨k*x.den+x.num, x.den⟩

def cross (x y : Column) : Int :=
  (x.num : Int)*y.den - (y.num : Int)*x.den

/-- Applying the same continued-fraction branch preserves the absolute
difference numerator and reverses its sign. -/
theorem cross_advance (k : Nat) (x y : Column) :
    cross (advance k x) (advance k y) = -cross x y := by
  simp only [advance, cross, Int.natCast_add, Int.natCast_mul]
  grind

theorem cross_two (a b : Nat) (x y : Column) :
    cross (advance b (advance a x)) (advance b (advance a y)) = cross x y := by
  simp only [cross_advance, Int.neg_neg]

theorem double_denominator {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : Column) : 2*x.den ≤ (advance b (advance a x)).den := by
  change 2*x.den ≤ b*(a*x.den+x.num)+x.den
  have h₁ : x.den ≤ a*x.den := by simpa using Nat.mul_le_mul_right x.den ha
  have h₂ : a*x.den+x.num ≤ b*(a*x.den+x.num) := by
    simpa using Nat.mul_le_mul_right (a*x.den+x.num) hb
  omega

/-- The denominator of the signed difference grows by at least a factor
of four in two branches, while its numerator is unchanged. -/
theorem difference_denominator_two {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x y : Column) :
    4*(x.den*y.den) ≤
      (advance b (advance a x)).den*(advance b (advance a y)).den := by
  have h := Nat.mul_le_mul (double_denominator ha hb x) (double_denominator ha hb y)
  calc
    _ = (2*x.den)*(2*y.den) := by grind
    _ ≤ _ := h

/-- Integer rounding of a decreasing branch gives a directed rational
interval after each step of the finite probability certificate. -/
theorem reversed_rounded_interval (l u m n : Nat) (h : l ≤ u) (hm : 0 < m+l) :
    n/(m+u) ≤ n/(m+l) := by
  exact Nat.div_le_div_left (by omega) hm

theorem golden_enclosure :
    let scale := 10^24
    let low := 618033988749894848204586
    let high := low+1
    low*low + low*scale < scale*scale ∧
      scale*scale < high*high + high*scale := by decide +kernel

/-- These outward decimal bounds for μ and log φ imply strict validity of
the concrete consecutive-radius coefficient 5.3374. -/
theorem radius_coefficient :
    53374 * (4*260820635 - 481211825) < 3*10000*10^9 := by decide +kernel

end CayleyGrowth.PositiveRuns

#print axioms CayleyGrowth.PositiveRuns.cross_advance
#print axioms CayleyGrowth.PositiveRuns.difference_denominator_two
#print axioms CayleyGrowth.PositiveRuns.reversed_rounded_interval
#print axioms CayleyGrowth.PositiveRuns.golden_enclosure
#print axioms CayleyGrowth.PositiveRuns.radius_coefficient

