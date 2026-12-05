import Init.Data.Int.Lemmas

namespace W122.FixedPairSections

/-- Four times the rescaled abscissa of twice the marked point. -/
def doubleX (a b t : Int) : Int := 1-2*(a+b)*t+(a-b)^2*t^2

/-- Eight times the corresponding ordinate. -/
def doubleY (a b t : Int) : Int := -8*a*b*t^2-(1+(a+b)*t)*doubleX a b t

theorem doubleOnCurve (a b t : Int) :
    (doubleY a b t)^2=(doubleX a b t+4*a*b*t^2)*
      (doubleX a b t+4*a*t)*(doubleX a b t+4*b*t) := by
  unfold doubleY doubleX
  grind

theorem specialFiber (a b : Int) : doubleX a b 0=1 ∧ doubleY a b 0= -1 := by
  unfold doubleY doubleX
  grind

theorem finiteFibers (a b c : Int) :
    ((a*b-a*c)*(a*b-b*c)*(a*c-b*c))^2=(a*b*c)^2*(a-b)^2*(a-c)^2*(b-c)^2 := by
  grind

theorem affineSection (a b u v q : Int) (hne : a≠b)
    (ha : a*(u*a+v)+q=0) (hb : b*(u*b+v)+q=0) :
    v= -u*(a+b) ∧ q=u*a*b := by
  have e : (a-b)*(u*(a+b)+v)=0 := by grind
  have d : a-b≠0 := by omega
  have h := (Int.mul_eq_zero.mp e).resolve_left d
  grind

theorem regularMark (a b c x : Int) (hc : c=a+b+a*b*x) :
    (1+a*x)*(1+b*x)*(1+c*x)=(1+c*x)^2 := by
  subst c
  grind

#print axioms doubleOnCurve
#print axioms specialFiber
#print axioms finiteFibers
#print axioms affineSection
#print axioms regularMark
end W122.FixedPairSections
