import Mathlib

/-! A square-free 304-edge seven-cube with 96 coordinate squares containing
exactly two edges. The bit mask is indexed by direction and then by the
endpoint with the direction bit deleted. -/

namespace MathFleet.W58.Q7Witness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def mask : Nat :=
  0xdbff96696996bdffdbff69969669bdffdbff96696996bdff3ce7e7dbe7dbdb6662bdbd7ebd7e7ee1917e7ebd7ebdbd6278e7e7e7e7e7e798

def edgeIndex (x i : Nat) : Nat :=
  64 * i + x % (1 <<< i) + (x >>> (i + 1)) * (1 <<< i)

def sides (g x i j : Nat) : Nat :=
  [g.testBit (edgeIndex x i), g.testBit (edgeIndex x j),
   g.testBit (edgeIndex (x ^^^ (1 <<< j)) i),
   g.testBit (edgeIndex (x ^^^ (1 <<< i)) j)].count true

def faceCounts (g : Nat) : List Nat :=
  (List.range 7).flatMap fun i =>
    (List.range 7).flatMap fun j =>
      if i < j then
        ((List.range 128).filter fun x => !x.testBit i && !x.testBit j).map
          fun x => sides g x i j
      else []

theorem edge_count : ((List.range 448).filter mask.testBit).length = 304 := by
  decide +kernel

theorem edge_unoriented : ∀ (x : Fin 128) (i : Fin 7),
    edgeIndex (x.val ^^^ (1 <<< i.val)) i.val = edgeIndex x.val i.val := by
  decide +kernel

theorem rooted_square_bounds : ∀ (x : Fin 128) (i j : Fin 7), i ≠ j →
    1 ≤ sides mask x.val i.val j.val ∧ sides mask x.val i.val j.val ≤ 3 := by
  decide +kernel

theorem face_histogram :
    (faceCounts mask).length = 672 ∧
    (List.range 5).map (fun n => (faceCounts mask).count n) = [0, 48, 96, 528, 0] := by
  decide +kernel

#print axioms edge_count
#print axioms edge_unoriented
#print axioms rooted_square_bounds
#print axioms face_histogram

end MathFleet.W58.Q7Witness
