import FleetHelpers.CoreDegreeFrontier

namespace FleetHelpers.TriangleDictionary

open FleetHelpers.CoreDegreeFrontier

/-- Index each old triple by the positions of its three contained pairs. -/
def row (n : Nat) (entry : List Nat × Nat) : Nat × List Nat :=
  (entry.2, ((pairs n).zipIdx.filter
    (fun p => p.1.all (fun i => decide (i ∈ entry.1)))).map Prod.snd)

def table (n : Nat) : List (Nat × List Nat) :=
  (triples n).zipIdx.map (row n)

/-- Keep precisely the rows whose old triples occur in the designated mask. -/
def select (mask : Nat) : List (Nat × List Nat) → List (List Nat)
  | [] => []
  | (i, clause) :: rows =>
    if mask.testBit i then clause :: select mask rows else select mask rows

private theorem filter_rows (n mask : Nat) (entries : List (List Nat × Nat)) :
    (entries.filter (fun p => mask.testBit p.2)).map (fun e => (row n e).2) =
      select mask (entries.map (row n)) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    cases h : mask.testBit entry.2 <;>
      simp only [List.filter_cons, List.map_cons, row, select, h, Bool.false_eq_true,
        if_false, if_true] at *
    all_goals rw [ih]

/-- A single exact dictionary determines the triangle clauses for every old mask. -/
theorem triangleClauses_eq {n : Nat} {rows : List (Nat × List Nat)}
    (h : table n = rows) (mask : Nat) :
    triangleClauses n mask = select mask rows := by
  subst rows
  exact filter_rows n mask (triples n).zipIdx

end FleetHelpers.TriangleDictionary
