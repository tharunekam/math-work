prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace MO515077.IntegralEntryMoment

abbrev Triple := Nat × Nat × Nat

def rowMoment (a b : Nat) : Triple := (a * a, a * b, b * b)

def upperMoment : Triple → Triple
  | (x, y, z) => (x, x + y, x + 2 * y + z)

def switchedMoment : Triple → Triple
  | (x, y, z) => (z, y + z, x + 2 * y + z)

theorem square_sum (a b : Nat) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.mul_comm b a]
  omega

theorem upper_row (a b : Nat) :
    rowMoment a (a + b) = upperMoment (rowMoment a b) := by
  change (a * a, a * (a + b), (a + b) * (a + b)) =
    (a * a, a * a + a * b, a * a + 2 * (a * b) + b * b)
  rw [Nat.mul_add a a b, square_sum]

theorem switched_row (a b : Nat) :
    rowMoment b (a + b) = switchedMoment (rowMoment a b) := by
  change (b * b, b * (a + b), (a + b) * (a + b)) =
    (b * b, a * b + b * b, a * a + 2 * (a * b) + b * b)
  rw [Nat.mul_add b a b, Nat.mul_comm b a, square_sum]

def addMoment : Triple → Triple → Triple
  | (a,b,c), (d,e,f) => (a+d,b+e,c+f)

private theorem last_add (a b c d e f : Nat) :
    (a+d)+2*(b+e)+(c+f) = (a+2*b+c)+(d+2*e+f) := by omega

theorem upper_add (a b c d e f : Nat) :
    upperMoment (addMoment (a,b,c) (d,e,f)) =
      addMoment (upperMoment (a,b,c)) (upperMoment (d,e,f)) := by
  change (a+d,(a+d)+(b+e),(a+d)+2*(b+e)+(c+f)) =
    (a+d,(a+b)+(d+e),(a+2*b+c)+(d+2*e+f))
  have mid : (a+d)+(b+e) = (a+b)+(d+e) := by omega
  rw [mid, last_add]

theorem switched_add (a b c d e f : Nat) :
    switchedMoment (addMoment (a,b,c) (d,e,f)) =
      addMoment (switchedMoment (a,b,c)) (switchedMoment (d,e,f)) := by
  change (c+f,(b+e)+(c+f),(a+d)+2*(b+e)+(c+f)) =
    (c+f,(b+c)+(e+f),(a+2*b+c)+(d+2*e+f))
  have mid : (b+e)+(c+f) = (b+c)+(e+f) := by omega
  rw [mid, last_add]

theorem strict_signed_increment {integralNext integralCurrent finiteNext finiteCurrent loss : Nat}
    (nextLower : integralNext ≤ finiteNext + loss)
    (currentUpper : finiteCurrent ≤ integralCurrent)
    (gain : integralCurrent + loss < integralNext) : finiteCurrent < finiteNext := by omega

#print axioms square_sum
#print axioms upper_row
#print axioms switched_row
#print axioms upper_add
#print axioms switched_add
#print axioms strict_signed_increment

end MO515077.IntegralEntryMoment
