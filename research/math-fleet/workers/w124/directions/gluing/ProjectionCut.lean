import Std

/-!
A cut of the six directions in a rooted STS(13) into two triples.
The twenty lines missing the root each meet the first half in 0, 1, 2 or 3
directions. Within either half, each of the three pairs of directions represents
four pairs of points. The following double count uses these two input totals.
-/
namespace MO460505.ProjectionCut

inductive Position
  | zero | one | two | three
  deriving DecidableEq

/-- Pairs of directions in the first part contributed by one line. -/
def leftPairs : Position → Nat
  | .zero | .one => 0
  | .two => 1
  | .three => 3

/-- Pairs of directions in the second part contributed by one line. -/
def rightPairs : Position → Nat
  | .zero => 3
  | .one => 1
  | .two | .three => 0

def allLeft : Position → Nat
  | .three => 1
  | _ => 0

def allRight : Position → Nat
  | .zero => 1
  | _ => 0

theorem countInteriorPairs (lines : List Position) :
    (lines.map leftPairs).sum + (lines.map rightPairs).sum =
      lines.length + 2 * ((lines.map allLeft).sum + (lines.map allRight).sum) := by
  induction lines with
  | nil => rfl
  | cons p ps ih =>
    cases p <;>
      simp only [List.map_cons, List.sum_cons, List.length_cons, leftPairs, rightPairs,
        allLeft, allRight] <;> omega

/-- Complementary direction triples together carry exactly two local lines. -/
theorem complementaryMultiplicity (lines : List Position)
    (size : lines.length = 20)
    (left : (lines.map leftPairs).sum = 12)
    (right : (lines.map rightPairs).sum = 12) :
    (lines.map allLeft).sum + (lines.map allRight).sum = 2 := by
  have identity := countInteriorPairs lines
  omega

/-- Twelve outside planes through each local line turn a cut into an exact
    demand on the counts of outside-plane projections, counted with multiplicity. -/
theorem externalDemands (lines : List Position)
    (size : lines.length = 20)
    (left : (lines.map leftPairs).sum = 12)
    (right : (lines.map rightPairs).sum = 12)
    (a b : Nat)
    (ha : a = 12 * (lines.map allLeft).sum)
    (hb : b = 12 * (lines.map allRight).sum) :
    a + b = 24 ∧ ((a = 0 ∧ b = 24) ∨ (a = 12 ∧ b = 12) ∨ (a = 24 ∧ b = 0)) := by
  have balance := complementaryMultiplicity lines size left right
  omega

#print axioms countInteriorPairs
#print axioms complementaryMultiplicity
#print axioms externalDemands

end MO460505.ProjectionCut
