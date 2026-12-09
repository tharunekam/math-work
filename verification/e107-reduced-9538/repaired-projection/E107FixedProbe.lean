import E107FixedLeaves

open OMA.E107CompactProof

def main (args : List String) : IO UInt32 := do
  let [first, last] := args | throw (IO.userError "Expected two case indices.")
  let some lo := first.toNat? | throw (IO.userError "Invalid first index.")
  let some hi := last.toNat? | throw (IO.userError "Invalid last index.")
  unless lo < hi && hi ≤ 990 do throw (IO.userError "Index range is outside [0, 990).")
  IO.println s!"rows {allSizes}"
  let tick ← IO.monoMsNow
  for i in [lo:hi] do
    if h : i < 990 then
      unless replayLeaf ⟨i,h⟩ do throw (IO.userError s!"Failed case index {i}")
      if i == lo || (i+1) % 50 == 0 then
        IO.println s!"passed through {i}, milliseconds {(← IO.monoMsNow)-tick}"
        (← IO.getStdout).flush
    else
      throw (IO.userError "Unexpected index.")
  IO.println s!"all {hi-lo} passed: [{lo},{hi}), milliseconds {(← IO.monoMsNow)-tick}"
  return 0
