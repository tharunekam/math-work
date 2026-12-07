import RankedRuntime

namespace W402.RankedRuntime.Unseeded

open W402.GrowthProgram

/-- Check one deficient vertex from a pair of nonadjacent marks without shortest paths.
This singleton version keeps both branches for every admissible old vertex. -/
def step (last : Nat) (byte : Nat → Nat) (g : Board) (cursor : Nat) :
    Option (List Board × Nat) := Id.run do
  let vertices := List.range g.size
  let high := maskOf (vertices.filter (fun v => 4 ≤ degree g v))
  if (members high).any (fun v => (row g v &&& (3 ||| high)) != 0) then return some ([],cursor)
  let eligible := vertices.filter (fun x => degree g x < quota x)
  let some (x, following) := W402.PreorderGraph.readPivot byte eligible cursor | return none
  let choices := maskOf (vertices.filter fun y =>
    y != x && !(x < 2 && y < 2) && !(row g x).testBit y &&
    !(y < 2 && 2 ≤ degree g y) &&
    !(3 ≤ degree g y && (row g y &&& (3 ||| high)) != 0))
  let excluded := blocked g last (last+1) 0 x (1 <<< x) choices
  return some (chooseOld last x 21 g (choices ^^^ excluded) (quota x - degree g x),following)

theorem forced_first_bundle :
    ((step 6 (fun _ => 0) ⟨2,0⟩ 0).map
      (fun result => (result.1.map (fun board => (board.size,board.bits)),result.2))) =
      some ([(4, 2^2 + 2^3 + 2^44 + 2^66)],1) := by
  decide +kernel

end W402.RankedRuntime.Unseeded
#print axioms W402.RankedRuntime.Unseeded.forced_first_bundle
