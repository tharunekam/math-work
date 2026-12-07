prelude
import FleetHelpers.EighteenOrientations.Core

namespace FleetHelpers.EighteenOrientations

noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def dimensions (pairs r blocks counts : Word) : Bool :=
  pairs.size == 324 && r.size == 18 && blocks.size == 3 && counts.size == 18 &&
  counts.toList.sum == 486 &&
  blocks.all (fun b => (indices.filter (fun i => b.testBit i)).length == 6)

def vertexGeometry (r blocks : Word) (i : Nat) : Bool :=
  (blocks.toList.filter (fun b => b.testBit i)).length == 1 &&
  (indices.filter (fun j => arc r i j)).length == 6 &&
  (indices.filter (fun j => arc r j i)).length == 6 &&
  indices.all (fun j =>
    !(arc r i j && arc r j i) &&
    (contains blocks i j == !(arc r i j || arc r j i)) &&
    (!contains blocks i j || blocks.all (fun b =>
      let x := row r i &&& b
      let y := row r j &&& b
      inside x y || inside y x)))

def above (i : Nat) : List (Nat × Nat) :=
  (indices.filter (fun j => i < j)).flatMap fun j =>
    (indices.filter (fun k => j < k)).map fun k => (j,k)

def ordinaryGeometry (pairs r counts : Word) (i : Nat) : Bool :=
  ((above i).filter (fun (j,k) => ordinary pairs i j k)).length == row counts i &&
  (above i).all (fun (j,k) => ordinary pairs i j k == onThree r i j k)

end
end FleetHelpers.EighteenOrientations
