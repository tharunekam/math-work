import EndpointProgram

/-! Test the prescribed 13-vertex positive diagram on the current labels. -/
namespace W402.Seeded.Negative2467
open W402.GrowthProgram

def edges : List (Nat × Nat) := [(2, 0), (3, 2), (4, 1), (4, 3), (5, 0), (6, 1), (7, 5), (8, 6), (9, 5), (9, 7), (10, 2), (11, 6), (12, 4)]

def contains (board : Board) : Bool :=
  decide (13 ≤ board.size) && edges.all (fun e => adjacent board e.1 e.2)

end W402.Seeded.Negative2467
