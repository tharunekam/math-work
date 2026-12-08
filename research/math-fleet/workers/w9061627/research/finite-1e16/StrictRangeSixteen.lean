import RangeSixteen
import DistinctDenominators

/-- The classical distinct-denominator conclusion through ten quadrillion. -/
theorem SierpinskiStrictRangeSixteen :
    ∀ n : ℕ, 3≤n → n≤10000000000000000 →
      ∃ x y z : ℕ, 0<x ∧ x<y ∧ y<z ∧
        (5:ℚ)/n=1/(x:ℚ)+1/(y:ℚ)+1/(z:ℚ) :=
  SierpinskiDistinct.range_of_rational_solutions _ SierpinskiRangeSixteen
