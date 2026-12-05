namespace W122.RegularFraction

theorem divisor_constraint {a m q t x : Int} (h : q*(1+a*x)=m*(1+a*t)) :
    a*(q*x-m*t)=m-q := by grind

theorem factored_product {a b t x m q : Int} (h : q*(1+a*x)=m*(1+a*t)) :
    q^2*((1+a*x)*(1+b*x)*(1+(a+b+a*b*t)*x)) =
      (1+a*t)^2*m*(1+b*x)*(m+q*b*x) := by
  have hc : q*(1+(a+b+a*b*t)*x)=(1+a*t)*(m+q*b*x) := by grind
  calc
    _ = (q*(1+a*x))*(1+b*x)*(q*(1+(a+b+a*b*t)*x)) := by grind
    _ = _ := by rw [h,hc]; grind

theorem norm_identity {m q k y z : Int} (h : (z+1)*(m+q*z)=k*y^2) :
    (2*q*z+m+q)^2-4*q*k*y^2=(m-q)^2 := by grind

#print axioms W122.RegularFraction.divisor_constraint
#print axioms W122.RegularFraction.factored_product
#print axioms W122.RegularFraction.norm_identity
end W122.RegularFraction
