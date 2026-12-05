namespace W122.RegularMarks

theorem factor_at_progression (b N n : Int) :
    (1+(n*N-1))*(1+b*(n*N-1))*(1+(1+b*N)*(n*N-1)) =
      N^2 * (n*(b*(n*N-1)+1)*(b*(n*N-1)+n)) := by grind

theorem pell_equation {n k z y : Int} (h : (z+1)*(z+n) = k*y^2) :
    (2*z+n+1)^2-4*k*y^2 = (n-1)^2 := by grind

#print axioms W122.RegularMarks.factor_at_progression
#print axioms W122.RegularMarks.pell_equation
end W122.RegularMarks
