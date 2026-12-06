import Std
namespace W163.FourCrossing

-- A row pair with the wrong XOR cannot be part of either complementary
-- forbidden column vector.
theorem mismatchExcludes (a b p q : Bool)
    (h : (a ^^ b) = !(p ^^ q)) :
    ¬ ((a = p ∧ b = q) ∨ (a = !p ∧ b = !q)) := by
  revert h
  cases a <;> cases b <;> cases p <;> cases q <;> decide

theorem mismatchChoice (a p q : Bool) :
    (a ^^ (a ^^ !(p ^^ q))) = !(p ^^ q) := by
  cases a <;> cases p <;> cases q <;> decide

def wt (lo hi : Nat) (b : Bool) : Nat := if b then lo else hi
def pairWeight (lo hi : Nat) (a b c d : Bool) : Nat :=
  wt lo hi a * wt lo hi b * wt lo hi c * wt lo hi d +
  wt lo hi (!a) * wt lo hi (!b) * wt lo hi (!c) * wt lo hi (!d)

theorem corner0 (a b c d : Bool) :
    2*127^2*321^2 ≤ pairWeight 127 321 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem corner1 (a b c d : Bool) :
    2*4^2*29^2 ≤ pairWeight 4 29 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem corner2 (a b c d : Bool) :
    2*2^2*21^2 ≤ pairWeight 2 21 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fourthCount : 2*(6+6-8)*6*6 = (288 : Nat) := by decide

-- Comparison before adding the additional fourth-event loss, exact integers.
theorem improvement :
  (448^4-2*127^2*321^2)*(33^4-2*4^2*29^2)*(23^4-2*2^2*21^2)*1048576
    < (1048576-85698)*448^4*33^4*23^4 := by decide

#print axioms mismatchExcludes
#print axioms mismatchChoice
#print axioms corner0
#print axioms corner1
#print axioms corner2
#print axioms fourthCount
#print axioms improvement
end W163.FourCrossing
