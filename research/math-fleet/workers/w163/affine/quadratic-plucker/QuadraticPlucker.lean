import Lean
namespace W163.QuadraticPlucker
def S (a b c : Bool) : Bool := (a ^^ b) ^^ c
theorem parityChange (a b c : Bool) :
    (S a b c ^^ S a b (c ^^ b)) = b := by
  cases a <;> cases b <;> cases c <;> decide
theorem replaceThird (a b c : Bool) :
    (S a b c ^^ S a b (c ^^ a)) = a := by
  cases a <;> cases b <;> cases c <;> decide
theorem isolate (a b c : Bool) (h : S a b c = false)
    (h' : S a b (c ^^ b) = false) : b = false := by
  revert h h'
  cases a <;> cases b <;> cases c <;> decide
theorem disjointEquality (p q : Bool) (h : (p ^^ q) = false) : p = q := by
  revert h
  cases p <;> cases q <;> decide
theorem fourParity (a b c k l u v : Bool) :
    (((a ^^ k) ^^ (b ^^ k)) ^^ ((c ^^ k) ^^ (S a b c ^^ u ^^ v ^^ l))) =
      (k ^^ u ^^ v ^^ l) := by
  cases a <;> cases b <;> cases c <;> cases k <;> cases l <;> cases u <;> cases v <;> decide
#print axioms parityChange
#print axioms replaceThird
#print axioms isolate
#print axioms disjointEquality
#print axioms fourParity
end W163.QuadraticPlucker
