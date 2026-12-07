import Init

namespace A087597.Consecutive

def T (n : Nat) : Nat := n*(n+1)/2

/-- With the first index at most 16, a three-digit extension chain has last
    value at most 13699, so its final triangular index is at most 165. -/
def triangleTable : List Nat := (List.range 166).map T

def tripleEnds : List Nat := triangleTable.filter fun z =>
  decide (100 ≤ z ∧ z < 13700) && triangleTable.contains (z/10) &&
    triangleTable.contains (z/100)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_exact : tripleEnds = [105, 153, 666] := by decide

def digitDiff (a b : Nat) : Nat := (a-b)+(b-a)

def diffSmall (v : Nat) : Nat :=
  if v < 10 then 0
  else if v < 100 then digitDiff (v/10) (v%10)
  else 10*digitDiff (v/100) (v/10%10) + digitDiff (v/10%10) (v%10)

def termTripleEnds : List Nat := tripleEnds.filter fun z =>
  [z, z/10, z/100].all fun a => triangleTable.contains (diffSmall a)

theorem term_table_exact : termTripleEnds = [105, 666] := by
  rw [termTripleEnds, table_exact]
  decide

#print axioms table_exact
#print axioms term_table_exact
end A087597.Consecutive

