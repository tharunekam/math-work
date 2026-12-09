prelude
import Support26407ZeroCheck
import Support26407ZeroFreeData

namespace Support26407ZeroValues
open Force8191Euler Support26407DirectMasks Support26407PackingRows Support26407PackingLedger
open Support26407PackingMass Support26407ChainGeometry Support26407PackingDP Support26407ZeroCheck

def upper (arm : Arm) (r : Row) :=
  let K := core arm r.mask
  let f := Support26407SieveBox.minPrime K
  let rs := Support26407ZeroFree.freeRoots.filter fun q => decide (f<q ∧ q∉banned arm)
  1217 + (rs.map (fun q => ceilUnits (2*L) (q-1))).sum +
    charges r.prices (2^(unusedAnchors K).length-1)

def valid (arm : Arm) (r : Row) :=
  let K := core arm r.mask
  check arm r && decide (eulerNum K*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
    (2*K.prod*(exceptionalFloor*exceptionalFloor))*(L-upper arm r))

end Support26407ZeroValues
