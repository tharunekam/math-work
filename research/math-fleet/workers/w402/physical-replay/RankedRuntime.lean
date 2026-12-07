import EndpointProgram
import PreorderGraph

namespace W402.RankedRuntime

open W402.GrowthProgram

def positions : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, mask =>
      if mask = 0 then [] else
        (mask ^^^ (mask-1)).log2 :: positions fuel (mask &&& (mask-1))

def members (mask : Nat) := positions 21 mask

def allBits (n : Nat) := 2^n-1

def row (g : Board) (v : Nat) : Nat := (g.bits >>> (22*v)) &&& 0x1fffff

def quota (x : Nat) := if x < 2 then 2 else 3

def maskOf (vs : List Nat) : Nat := vs.foldl (fun acc v => acc ||| (1 <<< v)) 0

def rowUnion (g : Board) (vs : Nat) : Nat :=
  (members vs).foldl (fun acc v => acc ||| row g v) 0

def balls (g : Board) : Nat → Nat → List Nat
  | 0, reached => [reached]
  | n+1, reached => reached :: balls g n (reached ||| rowUnion g reached)

def distanceTo (levels : List Nat) (v : Nat) : Nat :=
  (levels.findIdx? (fun mask => mask.testBit v)).getD 99

/-- Endpoints of simple paths of the specified dyadic cycle length minus one.
The running mask avoids searching a branch after every requested endpoint
has already been excluded.  The recursion never follows a used vertex. -/
def blocked (g : Board) (last : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel+1, depth, v, seen, wanted =>
    if wanted = 0 then 0 else
    let next := row g v &&& (0x1fffff ^^^ seen)
    let found := if depth = 2 || depth = 6 || depth = 14 then next &&& wanted else 0
    if depth = last || found = wanted then found else
    (members next).foldl (fun acc u => if acc = wanted then acc else
      acc ||| blocked g last fuel (depth+1) u (seen ||| (1 <<< u)) (wanted ^^^ acc)) found

def degree (g : Board) (v : Nat) := (members (row g v)).length

def fillFresh (pivot : Nat) : Nat → Board → Board
  | 0, g => g
  | n+1, g => fillFresh pivot n (addEdge g pivot g.size)

/-- The singleton version takes both branches for each admissible old vertex. -/
def chooseOld (last pivot : Nat) : Nat → Board → Nat → Nat → List Board
  | 0, g, pool, need =>
      if need = 0 then [g] else if pool = 0 && need+g.size ≤ 21 then [fillFresh pivot need g] else []
  | fuel+1, g, pool, need =>
      if need = 0 then [g] else if (members pool).length+(21-g.size) < need then [] else
      if pool = 0 then [fillFresh pivot need g] else
      let y := (pool ^^^ (pool-1)).log2
      let mask := 1 <<< y
      let rest := pool &&& (pool-1)
      let left := chooseOld last pivot fuel g rest need
      if blocked g last (last+1) 0 pivot (1 <<< pivot) mask ≠ 0 then left else
        left ++ chooseOld last pivot fuel (addEdge g pivot y) rest (need-1)

def step (last d : Nat) (byte : Nat → Nat) (g : Board) (cursor : Nat) :
    Option (List Board × Nat) := Id.run do
  let vertices := List.range g.size
  let high := maskOf (vertices.filter (fun v => 4 ≤ degree g v))
  if (members high).any (fun v => (row g v &&& (3 ||| high)) != 0) then return some ([],cursor)
  let left := balls g d 1
  let right := balls g d 2
  if distanceTo left 1 < d then return some ([],cursor)
  let eligible := vertices.filter (fun x => degree g x < quota x)
  let some (x, following) := W402.PreorderGraph.readPivot byte eligible cursor | return none
  let choices := maskOf (vertices.filter fun y =>
    y != x && !(row g x).testBit y &&
    !(y < 2 && 2 ≤ degree g y) &&
    !(3 ≤ degree g y && (row g y &&& (3 ||| high)) != 0) &&
    d ≤ min (distanceTo left x + distanceTo right y) (distanceTo right x + distanceTo left y) + 1)
  let excluded := blocked g last (last+1) 0 x (1 <<< x) choices
  return some (chooseOld last x 21 g (choices ^^^ excluded) (quota x - degree g x),following)

def seed (d : Nat) : Board :=
  let pairs := (0 :: (List.range (d-1)).map (fun x => x+2)) ++ [1]
  (pairs.zip (pairs.drop 1)).foldl (fun g xy => addEdge g xy.1 xy.2) ⟨d+1,0⟩

def replay (last distance : Nat) (byte : Nat → Nat) : Option Nat :=
  W402.PreorderGraph.check (step last distance byte) 200 (seed distance) 0

end W402.RankedRuntime
