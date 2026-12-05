import Queue
import Entries

namespace W40QueueEntries
open W40PairData W40FullPairs

def inputs (i : Nat) : Option (W40Reflection.Cube × W40Reflection.Cube × List Nat × W40ProgramSearch.Plan) := do
  let e := record i
  let z := e>>>24
  let (p,1) ← parse (z.log2+1) z | none
  let ids := W40PairFilter.select (filterWord i) (groupIds ((e>>>18)%64))
  return (cube (left e),cube (right e),ids,p)

def check (i : Nat) : Bool :=
  match inputs i with
  | some (a,b,ids,p) => W40OccurrenceQueue.accepts a b ids p
  | none => false

def witness (i : Nat) : Option W40BranchProgram.Program := do
  let (a,b,ids,p) ← inputs i
  W40OccurrenceQueue.result a b ids p

end W40QueueEntries
