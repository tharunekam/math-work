import SignedNine

namespace PentominoDeepOrdinary
open PentominoSignedNine

def transpose : PairType → PairType
  | .horizontal => .vertical
  | .vertical => .horizontal
  | .crossHorizontal => .crossVertical
  | .crossVertical => .crossHorizontal

/-- Entries of the depth-fifteen ordinary strip relation, indexed by side modulo six.
The two finite frontier certificates supply the actual geometric membership premise. -/
def allowed (side : Nat) (p q : PairType) : Prop :=
  match p, q with
  | .horizontal, .crossVertical | .crossVertical, .horizontal => side % 6 = 0
  | .horizontal, .crossHorizontal | .crossHorizontal, .horizontal => side % 6 = 4
  | _, _ => False

/-- If three neighboring corners are ordinary doubles, their shared corner cannot
project across both of its clean edge strips at once, at any side residue. -/
theorem no_adjacent_clean {n : Nat} (p q r : PairType)
    (vertical : allowed n p q) (horizontal : allowed n (transpose p) r) : False := by
  cases p <;> cases q <;> cases r <;> simp_all [allowed, transpose]

/-- A four-hole corner on a ten-hole board, or five-hole corner on an
eleven-hole board, consumes the entire hole budget outside the three doubles. -/
theorem concentrated_corner {extra north east south west interior : Nat}
    (budget : (2+extra)+2+2+2+north+east+south+west+interior = 8+extra) :
    north=0 ∧ east=0 ∧ south=0 ∧ west=0 ∧ interior=0 := by omega

end PentominoDeepOrdinary

#print axioms PentominoDeepOrdinary.no_adjacent_clean
#print axioms PentominoDeepOrdinary.concentrated_corner
