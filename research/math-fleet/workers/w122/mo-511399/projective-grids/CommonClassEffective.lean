import Init.Data.Int.Lemmas

namespace W122.CommonClassEffective

/-- The square gaps determine the first square root through a linear equation. -/
theorem recoverFirst (u h j p q D : Int)
    (left : h*(2*u-h)=p*D) (right : j*(2*u-j)=q*D) :
    2*u*(p*j-q*h)=p*j^2-q*h^2 := by
  have relation : q*(h*(2*u-h))=p*(j*(2*u-j)) := by
    rw [left,right]; grind
  grind

/-- A quasi-integrality inequality makes a chord between two integer squares short. -/
theorem boundedSquareGap (A D u h p t : Int)
    (Apos : 0<A) (upos : 0<u) (hn : 0≤h) (tpos : 0<t)
    (quasi : A*D^2<p*u^2) (gap : h*u≤t*D) :
    A*h^2 < p*t^2 := by
  have u2 := Int.mul_pos upos upos
  have t2 := Int.mul_pos tpos tpos
  have nn := Int.mul_nonneg hn (Int.le_of_lt upos)
  have sq := Int.mul_self_le_mul_self nn gap
  have lft := Int.mul_le_mul_of_nonneg_left sq (Int.le_of_lt Apos)
  have rgt := Int.mul_lt_mul_of_pos_right quasi t2
  have a : A*(h*u*(h*u))=A*h^2*(u*u) := by grind
  have b : A*(t*D*(t*D))=A*D^2*(t*t) := by grind
  have c : p*u^2*(t*t)=p*t^2*(u*u) := by grind
  rw [a,b] at lft
  rw [c] at rgt
  exact Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt lft rgt) (Int.le_of_lt u2)

/-- All three raw numerator formulas have the same homogeneous denominator. -/
theorem rawSquares (p q H J : Int) :
    (p*J^2-q*H^2)^2-p*(4*H*J*(J-H)*(p*J-q*H))
      = (p*J^2-q*H^2-2*H*(p*J-q*H))^2 ∧
    (p*J^2-q*H^2)^2-q*(4*H*J*(J-H)*(p*J-q*H))
      = (p*J^2-q*H^2-2*J*(p*J-q*H))^2 := by
  constructor <;> grind

#print axioms recoverFirst
#print axioms boundedSquareGap
#print axioms rawSquares
end W122.CommonClassEffective
