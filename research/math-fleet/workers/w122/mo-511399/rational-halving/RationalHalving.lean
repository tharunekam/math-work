import Init.Data.Rat.Lemmas

namespace W122.RationalHalving

theorem half_branch (u v w : Rat) :
    u^2+(u*v+v*w+w*u)=(u+v)*(u+w) := by grind

theorem half_ordinate (u v w : Rat) :
    u*v*w-(u+v+w)*(u*v+v*w+w*u)= -(u+v)*(v+w)*(w+u) := by grind

theorem half_on_curve (A B C : Rat) :
    (-A*B*C)^2=(A*B)*(A*C)*(B*C) := by grind

theorem half_tangent (u v w : Rat) :
    let A:=u+v
    let B:=v+w
    let C:=w+u
    (A*B)*(A*C)+(A*B)*(B*C)+(A*C)*(B*C) =
      2*(-A*B*C)*(-(u+v+w)) := by grind

theorem doubled_abscissa (x u v w : Rat) :
    (-(u+v+w))^2+((x-u^2)+(x-v^2)+(x-w^2))-
      2*(x+(u*v+v*w+w*u))=x := by grind

theorem doubled_ordinate (y u v w : Rat) :
    (-(u+v+w))*(u*v+v*w+w*u)-
      (-y-(u+v+w)*(u*v+v*w+w*u))=y := by grind

theorem translated_abscissa (e f g x m t : Rat)
    (hm : m*(x-e)=t) (h : t^2=(x-e)*(x-f)*(x-g)) (hn : x≠e) :
    (m^2+e+f+g-x-e-e)*(x-e)=(e-f)*(e-g) := by
  have hfac : (x-e)*(m^2*(x-e)-(x-f)*(x-g))=0 := by grind
  have hr : m^2*(x-e)=(x-f)*(x-g) := by grind
  grind

theorem doubled_branch_is_square (a b c : Rat) :
    (a*b+b*c+c*a)^2-4*a*b*c*(b+c)=(a*b+a*c-b*c)^2 := by grind

#print axioms doubled_branch_is_square
#print axioms half_branch
#print axioms half_ordinate
#print axioms half_on_curve
#print axioms half_tangent
#print axioms doubled_abscissa
#print axioms doubled_ordinate
#print axioms translated_abscissa

end W122.RationalHalving
