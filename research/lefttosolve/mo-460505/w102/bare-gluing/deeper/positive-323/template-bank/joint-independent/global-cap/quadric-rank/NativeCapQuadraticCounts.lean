import Std

namespace NativeCapQuadraticCounts

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

/-- An elementary finite-field step in the elliptic cone case. On a double
fibre the polar derivative of a quadratic with nonzero leading coefficient
cannot vanish at either of its two distinct roots. -/
theorem polarAtDoubleRoot :
    ∀ a b c u w : Fin 3, a ≠ 0 → u ≠ w →
      a * u * u + b * u + c = 0 →
      a * w * w + b * w + c = 0 → 2 * a * u + b ≠ 0 := by
  decide

/-- The restriction of a quadratic to a native plane in the basis of the
three quadrangle diagonals. Entries d,e,f are the mixed coefficients. -/
def quadratic (a b c d e f x y z : Fin 3) : Fin 3 :=
  a*x*x + b*y*y + c*z*z + d*x*y + e*x*z + f*y*z

theorem shortQuadrangleForcesDiagonal :
    ∀ a b c d e f : Fin 3,
      quadratic a b c d e f 1 1 1 = 0 →
      quadratic a b c d e f 1 1 2 = 0 →
      quadratic a b c d e f 1 2 1 = 0 →
      quadratic a b c d e f 1 2 2 = 0 →
      d = 0 ∧ e = 0 ∧ f = 0 ∧ a + b + c = 0 := by
  decide

theorem oppositeLeavesHaveNegatedHoleValue :
    ∀ a b c : Fin 3, a+b+c=0 →
      quadratic a b c 0 0 0 1 1 0 + c = 0 ∧
      quadratic a b c 0 0 0 1 2 0 + c = 0 := by
  decide


/-- A four-member pencil has common base size 121 minus nine for each
elliptic rank-six member. The cap is contained in its base. -/
theorem atMostOneElliptic (base elliptic : Nat)
    (pointCount : base + 9 * elliptic = 121) (capContained : 112 ≤ base) :
    elliptic ≤ 1 := by
  omega

/-- A pencil of four parabolic forms would yield more common secants than
pairs of points outside the cap in its nine-point complement. -/
theorem noFourParabolic (commonSecants : Nat)
    (secantCount : 6216 + 3 * commonSecants = 4 * 1680)
    (complementPairs : commonSecants ≤ 36) : False := by
  omega

/-- When exactly one form is an elliptic cone, each secant through the
vertex was counted ten times, and every other secant once. -/
theorem fiftySixDoubleFibres (doubleFibres coneSecants : Nat)
    (coneCount : coneSecants + 9 * doubleFibres = 1680)
    (pencilCount : 3 * 1680 + coneSecants = 6216) :
    doubleFibres = 56 := by
  omega

/-- The two numerical regimes of the independent pencil argument. The last
premise is supplied geometrically by the nonzero common zero in the polar
hyperplane. -/
theorem noPencilFromSecantData (base elliptic commonSecants doubleFibres coneSecants : Nat)
    (pointCount : base + 9 * elliptic = 121) (capContained : 112 ≤ base)
    (fourParabolic : elliptic = 0 →
      6216 + 3 * commonSecants = 4 * 1680 ∧ commonSecants ≤ 36)
    (oneCone : elliptic = 1 →
      coneSecants + 9 * doubleFibres = 1680 ∧
      3 * 1680 + coneSecants = 6216 ∧ doubleFibres < 56) : False := by
  have bound := atMostOneElliptic base elliptic pointCount capContained
  by_cases zero : elliptic = 0
  · obtain ⟨count, pairs⟩ := fourParabolic zero
    exact noFourParabolic commonSecants count pairs
  · have one : elliptic = 1 := by omega
    obtain ⟨cone, pencil, below⟩ := oneCone one
    have full := fiftySixDoubleFibres doubleFibres coneSecants cone pencil
    omega

/-- A nonshort centre has two exceptional host secants at most. Every
remaining double fibre has its own unordered pair of singleton fibres. -/
theorem projectionDegree (doubleFibres singletonFibres : Nat)
    (capSize : 2 * doubleFibres + singletonFibres = 112)
    (pairCover : 2 * doubleFibres ≤ singletonFibres * (singletonFibres - 1) + 4) :
    doubleFibres ≤ 50 ∧ 12 ≤ singletonFibres := by
  have bound : doubleFibres ≤ 50 := by
    by_contra tooMany
    have atMostTen : singletonFibres ≤ 10 := by omega
    have atMostNine : singletonFibres - 1 ≤ 9 := by omega
    have product := Nat.mul_le_mul atMostTen atMostNine
    omega
  exact ⟨bound, by omega⟩

/-- A variable lift of a projective 56-cap has 56 double fibres and
therefore violates the necessary projection bound of the host model. -/
theorem noVariableDoubleLift (singletonFibres : Nat)
    (capSize : 2 * 56 + singletonFibres = 112)
    (pairCover : 2 * 56 ≤ singletonFibres * (singletonFibres - 1) + 4) : False := by
  have bound := (projectionDegree 56 singletonFibres capSize pairCover).1
  omega

end NativeCapQuadraticCounts
