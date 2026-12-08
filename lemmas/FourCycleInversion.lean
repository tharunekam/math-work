import Init

namespace SquareAdditiveSearch.FourCycle

/-- Products of four signed roots obey both identities used to invert the
    reduced divisor ratio. The roots can be cleared to integers. -/
theorem cycleIdentities (A B C D : Int) :
    let T := (A+B)*(C+D)
    let U := (A+C)*(B+D)
    let S := (A+D)*(B+C)
    S*(T-U) = (A^2-D^2)*(C^2-B^2) ∧
    T*(S-U) = (A^2-B^2)*(C^2-D^2) := by
  dsimp
  constructor <;> grind

/-- This is the numerator equality underlying the exact rational-square
    sieve. L=m*l and H=n*h are allowed to have either sign. -/
theorem cycleSieve {T U S L H m n l h : Int}
    (first : S*(T-U)=L+H) (second : T*(S-U)=L)
    (ratio : n*T=m*U) (left : L=m*l) (right : H=n*h)
    (mpos : m ≠ 0) :
    U^2*(m-n)=n^2*(h+l) := by
  have e₁ : S*U*(m-n) = n*(L+H) := by
    calc
      _ = S*(m*U-n*U) := by grind
      _ = S*(n*T-n*U) := by rw [←ratio]
      _ = n*(S*(T-U)) := by grind
      _ = _ := by rw [first]
  have e₂ : m*U*(S-U) = n*L := by
    calc
      _ = n*T*(S-U) := by rw [ratio]
      _ = n*(T*(S-U)) := by grind
      _ = _ := by rw [second]
  have r : m*(U^2*(m-n))=m*(n^2*(h+l)) := by
    calc
      _ = m*(S*U*(m-n)) - (m*U*(S-U))*(m-n) := by grind
      _ = m*(n*(L+H))-(n*L)*(m-n) := by rw [e₁,e₂]
      _ = _ := by rw [left,right]; grind
  exact Int.eq_of_mul_eq_mul_left mpos r

/-- With T=(A+B)(C+D), the square y=(A+B)^2 satisfies an integer quadratic.
    This equation is homogeneous in the cleared roots and their square gaps. -/
theorem cycleInverse (A B C D : Int) :
    let y := (A+B)^2
    let Z := ((A+B)*(C+D))^2
    (Z-(C^2-D^2)^2)*y^2 - 2*(A^2+B^2-C^2-D^2)*Z*y+
      ((A^2-B^2)^2-Z)*Z=0 := by
  dsimp
  grind

#print axioms cycleIdentities
#print axioms cycleSieve
#print axioms cycleInverse

end SquareAdditiveSearch.FourCycle
