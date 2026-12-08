import ElevenCircularTable

namespace Erdos132.TenCircularTable
open Erdos132.ElevenCircularTable

def expandedHosts : List Host :=
  [⟨10,61,8,9⟩,⟨11,331,38,8⟩,⟨12,73,7,10⟩,⟨13,53,4,9⟩,
   ⟨14,113,2,7⟩,⟨15,31,3,8⟩,⟨16,97,19,5⟩,⟨17,103,3,4⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem regular_host_table : expandedHosts.all verify = true := by decide +kernel

def dodecagon : Host := ⟨12,73,7,10⟩

def projections (j : Nat) : List Nat :=
  (List.range 12).map fun a => trace dodecagon (2*a+24-j)

def survivors (j : Nat) : List Nat :=
  ((List.range 72).map (· + 1)).filter fun t =>
    !((t==1 || t==72) && j%2==0) &&
    decide (10 ≤ countBound dodecagon t (projections j) (old dodecagon))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem possible_axial_coordinates :
    survivors 0 = [] ∧ survivors 1 = [13,28,32,41,45,60] := by decide +kernel

def axisPoints : List Nat := [0,13,28,32,41,45,60]

def validPair (a b : Nat) : Bool :=
  let pins := (List.range 12).filter fun j => j!=a && j!=b
  let traceAt := fun i => trace dodecagon (2*i+23)
  let spokes := fun t : Nat => pins.map fun i => (1+t*t+73*73-t*traceAt i)%73
  let along := fun t u : Nat => ((t+73-u)%73)^2%73
  let palette := old dodecagon
  -- Every viable subset with at least two nonzero axial coordinates contains a pair.
  (axisPoints.drop 1).all fun t => (axisPoints.drop 1).all fun u =>
    t==u || decide (8 < (palette ++ spokes t ++ spokes u ++ [along t u]).eraseDups.length)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_two_off_host :
    (List.range 12).all (fun a => validPair a ((13-a)%12)) = true := by decide +kernel

#print axioms regular_host_table
#print axioms possible_axial_coordinates
#print axioms no_two_off_host
end Erdos132.TenCircularTable
