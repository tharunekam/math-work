import E19ProceduralCensus

namespace E19ProceduralOrder
open E19ProceduralCensus E19MaskKey E19LayerWitness

def decimal (n : Nat) : List Nat :=
  if n < 10 then [48+n] else [48+n/10,48+n%10]

private def adjacentDigits : List Nat → List Nat
  | [] => []
  | [x] => decimal x
  | x :: y :: rest => decimal x ++ 44 :: adjacentDigits (y :: rest)

def signature (base : Nat) (neighbors : List Nat) : List Nat :=
  decimal base ++ 58 :: adjacentDigits (neighbors.mergeSort (fun a b => decide (a ≤ b)))

def rank (signatures : List (List Nat)) : List Nat :=
  let sorted := (signatures.mergeSort lexLE).eraseDups
  signatures.map sorted.idxOf

def atNat (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

def refine (rows : Family) (w : Nat) : Nat → Nat → List Nat → List Nat → List Nat
  | 0,_,rowColors,_ => rowColors
  | fuel+1,previous,rowColors,siteColors =>
    let indices := List.range rows.length
    let sites := List.range w
    let nextRows := rank (indices.map fun i =>
      signature (atNat rowColors i) ((sites.filter fun v => (atNat rows i).testBit v).map (atNat siteColors)))
    let nextSites := rank (sites.map fun v =>
      signature (atNat siteColors v) ((indices.filter fun i => (atNat rows i).testBit v).map (atNat nextRows)))
    let count := nextRows.eraseDups.length + nextSites.eraseDups.length
    if count == previous then nextRows else refine rows w fuel count nextRows nextSites

private def insertPositions (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: ((insertPositions x ys).map (y :: ·))

private def arrangements : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (arrangements xs).flatMap (insertPositions x)

def rowOrders (groups : List (List Nat)) : List (List Nat) :=
  groups.foldr (fun group tails => (arrangements group).flatMap fun fragment =>
    tails.map (fragment ++ ·)) [[]]

def score (rows : Family) (w : Nat) : List Nat :=
  ((List.range w).map fun v => key v rows).mergeSort (fun a b => decide (a ≤ b))

/-- Refine the two incidence partitions and compare the sorted column
signatures within all tied row groups. The computed order is independently
checked on use by E19ProceduralCensus.child. -/
def order (rows : Family) : Family :=
  let w := width rows
  let indices := List.range rows.length
  let classes := refine rows w 25 0 (List.replicate rows.length 0) (List.replicate w 0)
  let labels := (classes.mergeSort (fun a b => decide (a ≤ b))).eraseDups
  let groups := labels.map fun c => (indices.filter fun i => atNat classes i == c).map (atNat rows)
  let options := rowOrders groups
  match options with
  | [] => rows
  | first :: rest =>
    (rest.foldl (fun current candidate =>
      let next := score candidate w
      if lexLE next current.1 then (next,candidate) else current) (score first w,first)).2

end E19ProceduralOrder
