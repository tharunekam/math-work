import Init

namespace Sierpinski.SharpWindow

/-- The first-alternative extremizer admits a witness at its fourteenth denominator. -/
theorem first_at_fourteen :
    let p := 1176517080549721
    let x := 235303416109958
    let a := 261461
    let b := 899956078
    5*x = p+69 ∧ 5*x ≤ 3*p ∧ a ∣ x ∧ b ∣ x ∧ 69 ∣ a+b := by
  decide +kernel

/-- The extremizer for either weighted alternative already works in the first one. -/
theorem either_at_eleven :
    let p := 36210726270007381
    let x := 7242145254001487
    let a := 521
    let b := 127027
    5*x = p+54 ∧ 5*x ≤ 3*p ∧ a ∣ x ∧ b ∣ x ∧ 54 ∣ a+b := by
  decide +kernel

/-- The one-divisor optimum of the preceding census. -/
theorem one_at_thirty_six :
    let p := 8052743820581461
    let x := 1610548764116328
    let a := 245766
    5*x = p+179 ∧ 5*x ≤ 3*p ∧ a ∣ x ∧ 179 ∣ a+1 := by
  decide +kernel

end Sierpinski.SharpWindow
#print axioms Sierpinski.SharpWindow.first_at_fourteen
#print axioms Sierpinski.SharpWindow.either_at_eleven
#print axioms Sierpinski.SharpWindow.one_at_thirty_six
