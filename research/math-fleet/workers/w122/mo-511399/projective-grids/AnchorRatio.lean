import Init.Data.Int.Lemmas

namespace W122.AnchorRatio

/-- The coefficient gap `k` associated with an intermediate gap `j`. -/
theorem anchoredIdentity (a x j k h d : Int)
    (cross : h*k*(1+(a+j)*x)=d*j*(1+(a+k)*x)) :
    (h*(1+a*x)-(d-h)*x*j)*k=d*(1+a*x)*j := by
  grind

/-- A Bézout certificate for the fraction provides a denominator-independent divisor. -/
theorem boundedDivisor (A x j k h d H D : Int)
    (coprime : H*h+D*d=1)
    (eq : (h*A-(d-h)*x*j)*k=d*A*j) :
    h*A-(d-h)*x*j ∣ A*j*(A+x*j) := by
  refine ⟨A*j*H+k*(H*x*j+D*(A+x*j)), ?_⟩
  have e : (h*A-(d-h)*x*j)*(A*j*H+k*(H*x*j+D*(A+x*j)))
       = A*j*H*(h*A-(d-h)*x*j) + ((h*A-(d-h)*x*j)*k)*(H*x*j+D*(A+x*j)) := by grind
  rw [e, eq]
  have same : A*j*H*(h*A-(d-h)*x*j)+(d*A*j)*(H*x*j+D*(A+x*j))
       = A*j*(A+x*j)*(H*h+D*d) := by grind
  rw [same,coprime]
  grind

#print axioms anchoredIdentity
#print axioms boundedDivisor
/-- The same denominator turns the square test into a single square class. -/
theorem normalizedOuter (a x j k h d : Int)
    (eq : (h*(1+a*x)-(d-h)*x*j)*k=d*(1+a*x)*j) :
    (h*(1+a*x)-(d-h)*x*j)*(1+(a+k)*x)
       =h*(1+a*x)*(1+(a+j)*x) := by
  have t:=congrArg (fun z : Int => z*x) eq
  grind

theorem squareClassIdentity (A B C E h y : Int)
    (outer : E*C=h*A*B) (square : y*y=A*B*C) :
    (E*h)*(y*y)=(h*A*B)^2 := by
  rw [square]
  have q : (E*h)*(A*B*C)=(h*A*B)*(E*C) := by grind
  rw [q,outer]
  grind

theorem squareDivisor (A B C E h d : Int) (ratio : E=d*A-(d-h)*B)
    (outer : E*C=h*A*B) : E ∣ h*d*A^2 := by
  refine ⟨h*A+(d-h)*C,?_⟩
  have first : E*(h*A+(d-h)*C)=h*A*E+(d-h)*(E*C) := by grind
  rw [first,outer,ratio]
  grind

#print axioms normalizedOuter
#print axioms squareClassIdentity
#print axioms squareDivisor
end W122.AnchorRatio
