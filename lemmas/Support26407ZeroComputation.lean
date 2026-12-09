prelude
import Support26407ZeroSorted
import Support26407ZeroValues

namespace Support26407ZeroComputation
open Support26407ZeroValues Support26407ZeroCheck Support26407ZeroSorted
open Support26407DirectMasks Support26407PackingRows Support26407PackingMass
open Support26407ChainGeometry Support26407PackingDP Force8191Euler

/-- This version uses a structural sorting function so that kernel evaluation
can inspect the anchor list even across compiled module boundaries. -/
def fast (arm : Arm) (r : Row) :=
  let K := core arm r.mask
  let A := fastAnchors K
  let f := Support26407SieveBox.minPrime K
  let bannedQ := banned arm
  let tags := (List.range (2^A.length)).all (fun s => s == 0 ||
    plane f bannedQ r.divisors (charges r.prices s) (2*(choose s A).prod) 16)
  let rs := Support26407ZeroFree.freeRoots.filter fun q => decide (f<q ∧ q∉bannedQ)
  let U := 1217+(rs.map (fun q => ceilUnits (2*L) (q-1))).sum+charges r.prices (2^A.length-1)
  tags && decide (eulerNum K*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
    (2*K.prod*(exceptionalFloor*exceptionalFloor))*(L-U))

theorem valid_eq (arm : Arm) (r : Row) : valid arm r = fast arm r := by
  simp only [valid,check,Support26407ZeroValues.upper,fast,agree]

#print axioms valid_eq
end Support26407ZeroComputation
