import CheckGuarded
open WitegPrintableRows WitegRejectedCover WitegForest
def main (args : List String) : IO Unit := do
  let start := (args[0]?.bind String.toNat?).getD 0
  let count := (args[1]?.bind String.toNat?).getD 922
  let rows := ((ordinaryRows.zip ordinaryStreams).map fun (w,s) => (w,s,Mode.ordinary)) ++ ((sixHoleRows.zip sixHolesStreams).map fun (w,s) => (w,s,Mode.sixHoles))
  let mut ix := start
  for (w,s,m) in (rows.drop start).take count do
    let ok := WitegPrintableSingle.test m w s
    IO.println (toString ix ++ "\t" ++ toString w ++ "\t" ++ toString ok)
    unless ok do throw (IO.userError ("remaining search base "++toString w))
    ix := ix+1
