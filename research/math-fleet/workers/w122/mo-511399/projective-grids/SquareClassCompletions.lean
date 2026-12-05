import Init.Data.Int.Lemmas

namespace W122.SquareClassCompletions

def value (a b c x : Nat) : Nat := (1+a*x)*(1+b*x)*(1+c*x)

theorem twoDistinctSquareCoefficients :
    1 < 57121 ∧ 57121 = 239^2 ∧
    57121 < 212520 ∧ 212520 < 2036161 ∧
    value 212520 2036161 1 1 = 930298^2 ∧
    value 212520 2036161 1 59 = 300630900^2 ∧
    value 212520 2036161 57121 1 = 157220362^2 ∧
    value 212520 2036161 57121 59 = 71249523300^2 := by decide

theorem oddRecurrenceStep (p a b j : Int) (hb : b=2*j+1) :
    2*p*a-b=2*(p*a-j-1)+1 := by grind

#print axioms twoDistinctSquareCoefficients
#print axioms oddRecurrenceStep
end W122.SquareClassCompletions
