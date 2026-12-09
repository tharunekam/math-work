import RankFourRecurrence

noncomputable section

namespace WastlundRankFourFormula

open WastlundRankFourRecurrence

/-! Fraction-free interface between Wästlund's fourteen rank-four equations
and the degree-six numerator of KSL/Machina Mathematica, Ideosphere v2
(2026-09-07), Definition 2.3 and Theorem 4.1. Their three tabulated
coefficient arrays are evaluated below by Horner's rule. This module proves
the recurrence identification, not their polynomial zero-free theorem. -/

def g2 (m n : ℂ) : ℂ :=
  m^2 * n^2 * (((-288) + n * (1032 + n * ((-1500) + n * (1080 + n * ((-372) + n * 48))))) + m * ((1032 + n * ((-3680) + n * (5306 + n * ((-3786) + n * (1294 + n * (-166)))))) + m * (((-1500) + n * (5306 + n * ((-7548) + n * (5303 + n * ((-1788) + n * 227))))) + m * ((1080 + n * ((-3786) + n * (5303 + n * ((-3658) + n * (1213 + n * (-152)))))) + m * (((-372) + n * (1294 + n * ((-1788) + n * (1213 + n * ((-396) + n * 49))))) + m * (48 + n * ((-166) + n * (227 + n * ((-152) + n * (49 + n * (-6)))))))))))

def g3 (m n : ℂ) : ℂ :=
  m^1 * n^1 * (((-288) + n * (672 + n * ((-120) + n * ((-600) + n * (408 + n * (-72)))))) + m * ((672 + n * ((-884) + n * ((-2090) + n * (4130 + n * ((-2182) + n * 354))))) + m * (((-120) + n * ((-2090) + n * (7997 + n * ((-9407) + n * (4267 + n * (-647)))))) + m * (((-600) + n * (4130 + n * ((-9407) + n * (9092 + n * ((-3757) + n * 542))))) + m * ((408 + n * ((-2182) + n * (4267 + n * ((-3757) + n * (1469 + n * (-205)))))) + m * ((-72) + n * (354 + n * ((-647) + n * (542 + n * ((-205) + n * 28))))))))))

def g4 (m n : ℂ) : ℂ :=
  m^1 * n^1 * ((288 + n * (480 + n * ((-1560) + n * (960 + n * (-168))))) + m * ((480 + n * ((-4312) + n * (6772 + n * ((-3512) + n * 572)))) + m * (((-1560) + n * (6772 + n * ((-8732) + n * (4172 + n * (-652))))) + m * ((960 + n * ((-3512) + n * (4172 + n * ((-1912) + n * 292)))) + m * ((-168) + n * (572 + n * ((-652) + n * (292 + n * (-44)))))))))

def falling (m n : ℂ) : ℂ :=
  m*(m-1)*(m-2)*(m-3)*n*(n-1)*(n-2)*(n-3)

def jansonRaw (m n z : ℂ) : ℂ :=
  (m*n-3*z)*(m*(n-1)-2*z)*(m*(n-2)-z)*
  ((m-1)*n-2*z)*((m-1)*(n-1)-z)*((m-2)*n-z)

/-- Delta times the published normalized numerator. -/
def rawNumerator (m n z : ℂ) : ℂ :=
  falling m n * jansonRaw m n z +
    g2 m n * z^2 + g3 m n * z^3 + g4 m n * z^4 + (22*falling m n)*z^5

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem numerator_identity (m n z : ℂ) :
    forwardNumerator m n z = horizon n * rawNumerator m n z := by
  unfold forwardNumerator horizon rawNumerator falling jansonRaw g2 g3 g4
  ring

end WastlundRankFourFormula
