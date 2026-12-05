import RegularCenterKernel
import Init.Data.List.Lemmas

namespace VegaRegularPacking
open VegaC00Primitive VegaRegularCenter
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def packing : List (Nat × Nat) := [(31,1),(242,3),(482,4),(916,3),(964,2),(968,3),(1140,3),(1636,4),(1810,3),(1825,2),(1826,3),(2226,1),(2597,1),(2602,1),(2660,1),(2708,1),(4421,1),(4426,1),(4449,1),(5204,1),(5394,1),(7312,1)]

def cutMasks : List Nat := [1452,1731,3398,3417,4774,4793,6460,6739]

def countOn (m i : Nat) : Nat :=
  tabulateSum 13 (fun j => choose (both (edge i j) (bit m j)) 1)

def isPentagon (m : Nat) : Bool :=
  both (Nat.beq (tabulateSum 13 (fun i => choose (bit m i) 1)) 5)
    (every 13 (fun i => either (no (bit m i)) (Nat.beq (countOn m i) 2)))

def copies (m i j : Nat) : Bool :=
  both (edge i j) (both (bit m i) (bit m j))

def packedWeight (i j : Nat) : Nat :=
  (packing.map (fun entry => choose (copies entry.1 i j) entry.2)).sum

def neighborhoodMass (m i : Nat) : Nat :=
  tabulateSum 13 (fun j => choose (both (edge i j) (bit m j)) (capacity j))

def cutValue (m : Nat) : Nat :=
  tabulateSum 13 (fun i => choose (bit m i)
    (Nat.mul (capacity i) (Nat.sub 12 (neighborhoodMass m i))))

def allRestoring (m : Nat) : Bool :=
  match Nat.beq (mass capacity m) 17 with
  | true => every 13 (fun i => either (bit m i) (Nat.ble 16 (Nat.mul 2 (neighborhoodMass m i))))
  | false => both (Nat.beq (mass capacity m) 18)
      (every 13 (fun i => either (no (bit m i)) (Nat.ble (Nat.mul 2 (neighborhoodMass m i)) 8)))

theorem original_pentagons : packing.all (fun e => isPentagon e.1) = true := rfl

theorem forty_two_copies : (packing.map Prod.snd).sum = 42 := rfl

theorem weighted_edge_decomposition : every 13 (fun i => every 13 (fun j =>
    Nat.beq (packedWeight i j) (choose (edge i j) (Nat.mul (capacity i) (capacity j))))) = true := rfl

theorem extremal_values : cutMasks.all (fun m => Nat.beq (cutValue m) 168) = true := rfl

theorem all_restoring_slopes : cutMasks.all allRestoring = true := rfl

end
end VegaRegularPacking
#print axioms VegaRegularPacking.original_pentagons
#print axioms VegaRegularPacking.forty_two_copies
#print axioms VegaRegularPacking.weighted_edge_decomposition
#print axioms VegaRegularPacking.extremal_values
#print axioms VegaRegularPacking.all_restoring_slopes
