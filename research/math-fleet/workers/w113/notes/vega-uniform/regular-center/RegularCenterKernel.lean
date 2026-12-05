prelude
import C00PrimitiveGuard

namespace VegaRegularCenter
open VegaC00Primitive
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def capacity : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 1
  | 4 => 3
  | 5 => 4
  | 6 => 4
  | 7 => 3
  | 8 => 4
  | 9 => 4
  | 10 => 3
  | 11 => 1
  | 12 => 1
  | _ => 0

def optimalHalf : Nat → Nat
  | 0 => 0
  | 1 => 5
  | 2 => 6
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 8
  | 7 => 0
  | 8 => 8
  | 9 => 0
  | 10 => 6
  | 11 => 2
  | 12 => 0
  | _ => 0

def sharpEndpoint : Nat → Nat
  | 0 => 0
  | 1 => 105
  | 2 => 70
  | 3 => 70
  | 4 => 105
  | 5 => 105
  | 6 => 140
  | 7 => 105
  | 8 => 105
  | 9 => 140
  | 10 => 105
  | 11 => 35
  | 12 => 35
  | _ => 0

def uniformBoundary : Nat → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 5
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | 9 => 3
  | 10 => 2
  | 11 => 3
  | 12 => 2
  | _ => 0

def isNeighborhood (m : Nat) : Bool :=
  no (every 13 (fun i => no (Nat.beq m (rowMask i))))

def passes (m : Nat) : Bool :=
  both (Nat.ble (mass capacity m) 12)
    (both (equalBool (Nat.beq (mass capacity m) 12) (isNeighborhood m))
      (both (Nat.ble (mass sharpEndpoint m) 385)
        (Nat.ble (mass uniformBoundary m) 14)))

theorem regular_mass : Eq (tabulateSum 13 capacity) 35 := rfl

theorem regular_rows : Eq (every 13 (fun i => Nat.beq (mass capacity (rowMask i)) 12)) true := rfl

theorem original_open_cell_guards :
    Eq (both (baseC capacity) (both (baseU capacity) (lowBoth capacity))) true := rfl

theorem half_fits :
    Eq (every 13 (fun i => Nat.ble (optimalHalf i) (Nat.mul 2 (capacity i)))) true := rfl

theorem half_mass : Eq (tabulateSum 13 optimalHalf) 35 := rfl

theorem half_ordered_energy : Eq (energy optimalHalf optimalHalf) 176 := rfl

theorem sharp_endpoint_mass : Eq (tabulateSum 13 sharpEndpoint) 1120 := rfl

theorem uniform_boundary_tie : Eq (mass uniformBoundary 312) 14 := rfl

theorem original_independent_census :
    Eq (sumIndependent (fun m => choose (no (passes m)) 1) 13 0) 0 := rfl

end
end VegaRegularCenter
#print axioms VegaRegularCenter.regular_mass
#print axioms VegaRegularCenter.regular_rows
#print axioms VegaRegularCenter.original_open_cell_guards
#print axioms VegaRegularCenter.half_fits
#print axioms VegaRegularCenter.half_mass
#print axioms VegaRegularCenter.half_ordered_energy
#print axioms VegaRegularCenter.sharp_endpoint_mass
#print axioms VegaRegularCenter.uniform_boundary_tie
#print axioms VegaRegularCenter.original_independent_census
