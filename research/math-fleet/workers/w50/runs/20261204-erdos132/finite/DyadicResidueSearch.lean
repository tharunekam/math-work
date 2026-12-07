import DyadicResidueTables

namespace Erdos132.DyadicResidueSearch

def bits (n : Nat) : Nat := (1 <<< n) - 1

private def indexList (n : Nat) : List Nat := List.range n

/-- Rows are bit masks on physical sites. Two copies of a residue have zero
mutual distance and exactly the same marked neighbours among earlier sites. -/
def addSite (red : Array Nat) (sites rows : Array Nat) (v : Nat) : Array Nat :=
  let n := sites.size
  let r := red[v]!
  let incoming := (indexList n).foldl (fun m i =>
    if r.testBit sites[i]! then m ||| (1 <<< i) else m) 0
  ((indexList n).toArray.map fun i =>
    if incoming.testBit i then rows[i]! ||| (1 <<< n) else rows[i]!).push incoming

/-- A complete bipartite component plus any isolated vertices. -/
def partitioned (rows : Array Nat) (scope : Nat) (restricted : Bool) : Bool := Id.run do
  let mut left := 0
  let mut right := 0
  let mut active := 0
  let mut first := true
  for i in indexList rows.size do
    if scope.testBit i then
      let line := scope &&& rows[i]!
      if line != 0 then
        active := active ||| (1 <<< i)
        if first then
          first := false
          right := line
  if first then return true
  left := active ^^^ right
  for i in indexList rows.size do
    if active.testBit i then
      if (scope &&& rows[i]!) != (if left.testBit i then right else left) then return false
  if !restricted then return true
  let m := (indexList rows.size).countP fun i => left.testBit i
  let n := (indexList rows.size).countP fun i => right.testBit i
  return m == 1 || n == 1 || (m == 2 && n == 2)

def hereditary (rows : Array Nat) : Bool := Id.run do
  let n := rows.size
  for i in indexList n do
    for j in indexList i do
      let ri := rows[i]!
      let rj := rows[j]!
      let cm := ri &&& rj
      for a in indexList n do
        if cm.testBit a then
          if ri.testBit j && ((cm &&& rows[a]!) != 0) then return false
          for b in indexList a do
            if cm.testBit b && !(rows[a]!.testBit b) then
              let except := rows[a]! ||| rows[b]! ||| (1 <<< a) ||| (1 <<< b)
              if (cm &&& (bits n ^^^ except)) != 0 then return false
      if !(ri.testBit j) then
        let forbidden := ri ||| rj ||| (1 <<< i) ||| (1 <<< j)
        if !(partitioned rows (bits n ^^^ forbidden) false) then return false
  return true

def extend (red allowed : Array Nat) (fuel : Nat) (sites rows : Array Nat)
    (choices : List Nat) : Bool :=
  if !hereditary rows then true
  else if sites.size == 10 then partitioned rows (bits 10) true
  else if sites.size + 2*choices.length < 10 then true
  else match fuel with
  | 0 => false
  | f + 1 => (choices.zipIdx).all fun entry =>
      let v := entry.1
      let tail := (choices.drop (entry.2+1)).filter fun w => allowed[v]!.testBit w
      let row₁ := addSite red sites rows v
      let site₁ := sites.push v
      extend red allowed f site₁ row₁ tail &&
        (decide (sites.size+2>10) || extend red allowed f (site₁.push v) (addSite red site₁ row₁ v) tail)

/-- One shard fixes the least optional residue, in addition to 0 and e₁. -/
def shard (minus : Bool) (least : Nat) : Bool := Id.run do
  let red := if minus then DyadicResidueTables.minusRed else DyadicResidueTables.plusRed
  let allowed := if minus then DyadicResidueTables.minusAllowed else DyadicResidueTables.plusAllowed
  if decide (least < 2) || decide (least ≥ red.size) then return true
  for i in [1,2] do
    for j in [1,2] do
      let base := (List.replicate i 0 ++ List.replicate j 1).toArray
      let mut sites := #[]
      let mut rows := #[]
      for v in base do
        rows := addSite red sites rows v
        sites := sites.push v
      let tail := (indexList red.size).filter fun w => decide (least<w) && allowed[least]!.testBit w
      let row₁ := addSite red sites rows least
      let site₁ := sites.push least
      if !extend red allowed 10 site₁ row₁ tail then return false
      if !extend red allowed 10 (site₁.push least) (addSite red site₁ row₁ least) tail then return false
  return true

end Erdos132.DyadicResidueSearch
