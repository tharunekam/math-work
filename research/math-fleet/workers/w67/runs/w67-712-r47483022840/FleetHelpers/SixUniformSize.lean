import FleetHelpers.SixColorMasks
namespace FleetHelpers.SixUniformSize
open FleetHelpers.SixColorMasks
def checked (k : Nat) : Bool := (List.range 256).all fun j =>
  let m := k*256+j
  !(balanced m) || orderedEdges m == 120
end FleetHelpers.SixUniformSize
