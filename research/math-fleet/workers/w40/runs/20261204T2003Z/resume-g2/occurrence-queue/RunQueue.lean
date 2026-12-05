import QueueEntries

private def shape : W40BranchProgram.Program → Nat × Nat
  | .leaf xs _ => (0,xs.length+1)
  | .split xs _ a b =>
    let p := shape a
    let q := shape b
    (p.1+q.1+1,p.2+q.2+xs.length)

def main (args : List String) : IO Unit := do
  let indices := if args.isEmpty then List.range 1899 else args.map String.toNat!
  for i in indices do
    let start ← IO.monoMsNow
    let some (a,b,rows,p) := W40QueueEntries.inputs i | throw (IO.userError "parse")
    let q0 ← IO.monoMsNow
    let some proof := W40OccurrenceQueue.result a b rows p | throw (IO.userError s!"no witness: {i}")
    let q1 ← IO.monoMsNow
    let ok := W40BranchProgram.check a b proof
    if !ok then throw (IO.userError s!"invalid witness: {i}")
    let q2 ← IO.monoMsNow
    let (splits,reasons) := shape proof
    IO.println s!"{i} {rows.length} {splits} {reasons} {q0-start} {q1-q0} {q2-q1} {ok}"
    (← IO.getStdout).flush
