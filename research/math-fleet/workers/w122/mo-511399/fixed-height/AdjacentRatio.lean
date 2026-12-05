namespace W122.AdjacentRatio

def slope (p s r : Int) : Int :=
  (p+1)^2*((2*p+1)*s-2)*r + 2*((p+2)-s*(p+1)^2)-1

theorem integral_normalization (p s r : Int) :
    p^2*slope p s r = (p+1)^2*((s*p-1)+(r*p-1)+(s*p-1)*(r*p-1)*(2*p+1))+1 := by
  unfold slope; grind

theorem marked_anchor (p s r : Int) :
    p^2*(1+slope p s r*(2*p+1)) = (p+1)^2*(1+(s*p-1)*(2*p+1))*(1+(r*p-1)*(2*p+1)) := by
  unfold slope; grind

theorem second_input (p s r : Int) :
    (1+(s*p-1))*(1+(r*p-1))*(1+slope p s r) =
      p^2*s*r*((p+1)^2*((2*p+1)*s-2)*r+2*((p+2)-s*(p+1)^2)) := by
  unfold slope; grind

theorem pell {A B r k Y : Int} (h : r*(A*r+B)=k*Y^2) :
    (2*A*r+B)^2-4*A*k*Y^2=B^2 := by grind

#print axioms integral_normalization
#print axioms marked_anchor
#print axioms second_input
#print axioms pell
end W122.AdjacentRatio
