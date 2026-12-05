import FastUnrank
def main : IO Unit := do
  for (a,b) in [(true,true),(true,false),(false,true),(false,false)] do
    for i in [:35750] do
      let x := W40Ordinal.ruleAt a b i
      let y := W40FastOrdinal.ruleAt a b i
      if x != y then throw (IO.userError s!"ordinal mismatch {i}: {x} vs {y}")
  IO.println "143000 rows: all four signed rule tables matched at every index 0 through 35749"
