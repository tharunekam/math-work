import Lean
namespace W163.RankOneFiber
theorem twoTwo (a b : Bool) : ((a ^^ a) ^^ (b ^^ b)) = false := by
  cases a <;> cases b <;> decide
theorem twoOneOne (a b c : Bool) : ((a ^^ b) ^^ (c ^^ c)) = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide
theorem threeOne (f a b c : Bool) :
    (f ^^ ((a ^^ b) ^^ c)) = false ↔ f = ((a ^^ b) ^^ c) := by
  cases f <;> cases a <;> cases b <;> cases c <;> decide
theorem fourInternal (a b c d e f : Bool) :
    ((((a ^^ b) ^^ d) ^^ ((a ^^ c) ^^ e)) ^^ (((b ^^ c) ^^ f) ^^ ((d ^^ e) ^^ f))) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
#print axioms twoTwo
#print axioms twoOneOne
#print axioms threeOne
#print axioms fourInternal
end W163.RankOneFiber
