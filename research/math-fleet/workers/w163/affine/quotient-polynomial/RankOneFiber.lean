import Mathlib
namespace W163RankOneFiber
theorem twoTwo (a b : ZMod 2) : a + a + b + b = 0 := by
  revert a b
  decide
theorem twoOneOne (a b c : ZMod 2) : a + b + c + c = a + b := by
  revert a b c
  decide
theorem threeOne (f a b c : ZMod 2) : f + a + b + c = 0 ↔ f = a + b + c := by
  revert f a b c
  decide
theorem fourInternal (a b c d e f : ZMod 2) :
    (a+b+d) + (a+c+e) + (b+c+f) + (d+e+f) = 0 := by
  revert a b c d e f
  decide
#print axioms twoTwo
#print axioms twoOneOne
#print axioms threeOne
#print axioms fourInternal
end W163RankOneFiber
