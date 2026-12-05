import Init.Data.Rat.Lemmas

namespace W122.PellIndices

theorem p_recurrence (p q : Int) :
    34*(4*q-1)-(4*p-1) = 4*(34*q-p-8)-1 := by grind

theorem t_recurrence (t w : Int) :
    34*(6*w+1)-(6*t+1)-8=6*(34*w-t+4)+1 := by grind

theorem coefficient_parameter (t : Int) :
    let p:=6*t+1
    p*(p-1)=6*((6*t+1)*t) ∧
    (2*p+1)*(p-1)=6*((12*t+3)*t) ∧
    2*p*(2*p+1)=6*((6*t+1)*(4*t+1)) := by grind

theorem degenerate_product (x : Int) :
    (1+0*x)*(1+0*x)*(1+1*x)=x+1 := by grind

theorem extreme_squares (t : Int) :
    1+24*((6*t+1)*t)=(12*t+1)^2 ∧
    1+24*((6*t+1)*(4*t+1))=(24*t+5)^2 := by grind

#print axioms p_recurrence
#print axioms t_recurrence
#print axioms coefficient_parameter
#print axioms degenerate_product
#print axioms extreme_squares

end W122.PellIndices
