module
prelude
public import FrontierCandidates

@[expose] public section

namespace Erdos41.RootedDepth22Lower

/-- The prescribed prefix, with its most recent entry first. -/
def reversedPrefix : List Nat := [1566,1297,1007,769,546,393,300,126,83,38,26,4,1,0]
def deadline (i : Nat) : Nat := (12861*i^3-1)/10648
def childDies (x : Nat) : Bool := FrontierCandidates.empty deadline 7 15 (x::reversedPrefix)

end Erdos41.RootedDepth22Lower
