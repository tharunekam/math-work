import Mathlib

namespace W163.GrassmannSaturation

def minor (a b c d : Bool) : Bool := (a && d) ^^ (b && c)

theorem doublePair (a b c d : Bool) :
    (a && b && c && d) = ((a && d && minor a b c d) ^^ (a && d)) := by
  revert a b c d
  decide

theorem singletonDouble (a b c d : Bool) :
    (a && c && d) = ((c && minor a b c d) ^^ (b && c)) := by
  revert a b c d
  decide

theorem otherSingletonDouble (a b c d : Bool) :
    (b && c && d) = ((d && minor a b c d) ^^ (a && d)) := by
  revert a b c d
  decide

theorem doubleTriple (a b c d e f : Bool) :
    (a && b && c && d && e && f) =
      ((a && f && minor a b c d && minor c d e f) ^^
       (a && c && d && f) ^^ (a && b && c && f) ^^
       (a && d && e && f)) := by
  revert a b c d e f
  decide

theorem pointPairParity (a b x : Bool) :
    ((a ^^ x) ^^ (b ^^ x)) = (a ^^ b) := by
  revert a b x
  decide

#print axioms doublePair
#print axioms singletonDouble
#print axioms otherSingletonDouble
#print axioms doubleTriple
#print axioms pointPairParity

end W163.GrassmannSaturation
