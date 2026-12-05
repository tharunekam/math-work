module
prelude
public import FrontierSplitting
public import FrontierExactBitset

@[expose] public section

namespace Erdos41.RootedDepth21Lower

/-- The prescribed prefix, with its most recent entry first. -/
def reversedPrefix : List Nat := [1566,1297,1007,769,546,393,300,126,83,38,26,4,1,0]
def deadline (i : Nat) : Nat := (10704*i^3-1)/9261
def block (r : List Nat) : Nat := FrontierExactBitset.sparseBlocked [6055,6080,10357,3781,3944,4178] r
def childDies (x : Nat) : Bool := FrontierSearch.empty block deadline 6 15 (x::reversedPrefix)

end Erdos41.RootedDepth21Lower
