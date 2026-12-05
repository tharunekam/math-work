import Std

/-! The finite colour rule in Turán's three-part tetrahedron-free construction. -/

namespace FleetHelpers.CyclicPattern

def cyclicTriple (a b c : Fin 3) : Bool :=
  ((a != b) && (a != c) && (b != c)) ||
  ((a == b) && (c == a + 1)) ||
  ((b == c) && (a == b + 1)) ||
  ((c == a) && (b == c + 1))

/-- Four colours cannot make all their triples edges. -/
theorem four_colors :
    ∀ a b c d : Fin 3, ¬ (cyclicTriple a b c = true ∧ cyclicTriple a b d = true ∧
      cyclicTriple a c d = true ∧ cyclicTriple b c d = true) := by
  decide

/-- The 27 ordered triples, with each of the three colours in each position. -/
def orderedTriples : List (Fin 3 × Fin 3 × Fin 3) :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 3).flatMap fun b => (List.finRange 3).map fun c => (a, b, c)

theorem orderedTriples_length : orderedTriples.length = 27 := by decide

theorem acceptedTriples_count :
    (orderedTriples.map (fun t => cyclicTriple t.1 t.2.1 t.2.2)).count true = 15 := by
  decide

end FleetHelpers.CyclicPattern
