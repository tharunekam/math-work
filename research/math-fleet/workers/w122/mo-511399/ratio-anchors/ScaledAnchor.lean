namespace W122.ScaledAnchor

theorem forced_input {Q d t a b : Int} (h : Q^2=1+d*t) :
    1+(Q^2*(a+b+a*b*t)+d)*t = Q^2*(1+a*t)*(1+b*t) := by grind

theorem second_factor (Q d t a b x : Int) :
    1+(Q^2*(a+b+a*b*t)+d)*x = 1+(Q^2*a+d)*x+Q^2*(1+a*t)*(b*x) := by grind

theorem norm_identity {n m z k Y : Int} (h : (1+z)*(m+n*z)=k*Y^2) :
    (2*n*z+m+n)^2-4*n*k*Y^2=(m-n)^2 := by grind

#print axioms W122.ScaledAnchor.forced_input
#print axioms W122.ScaledAnchor.second_factor
#print axioms W122.ScaledAnchor.norm_identity
end W122.ScaledAnchor
