import E19ProceduralOrder

namespace E19ProceduralPaint
open E19ProceduralCensus E19SurvivorRouter

private def search (limit : Nat) : List Nat → Nat → Nat → Option (List (Nat × Nat))
  | [],_,_ => some []
  | mask :: rest,used,occupied =>
    (List.range (min (used+1) limit)).findSome? fun color =>
      let shift := 12*color
      if ((occupied >>> shift) &&& mask) = 0 then
        (search limit rest (max used (color+1)) (occupied ||| (mask <<< shift))).map
          (fun result => (mask,color) :: result)
      else none

def assignment (rows : Family) (limit : Nat) : Option Nat :=
  let degree := fun m => (rows.filter fun n => n != m && (n &&& m) != 0).length
  let prioritized := rows.mergeSort (fun a b => decide (degree b ≤ degree a))
  (search limit prioritized 0 0).map fun labeling =>
    rows.foldr (fun mask word =>
      let found := labeling.find? fun e => e.1 == mask
      (found.map Prod.snd).getD 0 + 8*word) 0

def hint (rows : Family) : Nat × Nat :=
  let k := 5-cap rows
  if rows.length < 6 then (0,0)
  else match assignment rows k with
    | none => (0,0)
    | some word => (k,word)

def bank := pool E19ProceduralOrder.order hint

end E19ProceduralPaint
