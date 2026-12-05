import Rice
import GlobalInitial
open W40PackedBoard
def main : IO Unit := do
  let mut visits := 0
  let mut b := W40TrieGlobalInitial.normalized.val
  let mask := (1 <<< 17329)-1
  for i in [:220] do
    let rows := W40RiceTape.span i 1
    visits := visits + rows.length
    b := sweep (rows.map W40Joint.read) mask b
  unless visits == 52664 && (conflicts b 1040 &&& mask) == mask do
    throw (IO.userError "peer program did not close the geometric cases")
  IO.println s!"All 17329 geometric worlds closed using {visits} original rows across 220 stages."
