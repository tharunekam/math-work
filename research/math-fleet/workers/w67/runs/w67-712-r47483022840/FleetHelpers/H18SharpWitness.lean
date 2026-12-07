prelude
import FleetHelpers.MarkedExamples.Core

namespace FleetHelpers.H18SharpWitness
open FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 15000000

def ordinary218 : Family := ⟨14,0,0,#[0,15104,6928,6448,6444,6424,15232,16192,9982,15814,15232,9982,9982,8130,15104,0,15120,15152,15148,15128,16256,16192,1277,1277,15296,1277,1277,1277,6928,15120,0,6960,1259,6936,16272,16208,9451,9451,15312,9451,9451,8130,6448,15152,6960,0,1223,1095,15280,16208,9927,15814,15280,9927,9927,8130,6444,15148,1259,1223,0,1223,15148,15148,9923,15810,15148,9923,9923,8130,6424,15128,6936,1095,1223,0,16280,16208,9927,15814,15320,9927,9927,8130,15232,16256,16272,15280,15148,16280,0,47,6207,63,38,4415,2367,63,16192,16192,16208,16208,15148,16208,47,0,6207,63,47,4415,2367,63,9982,1277,9451,9927,9923,9927,6207,6207,0,6201,6207,9920,9920,6205,15814,1277,9451,15814,15810,15814,63,63,6201,0,63,4409,2361,61,15232,15296,15312,15280,15148,15320,38,47,6207,63,0,4415,2367,63,9982,1277,9451,9927,9923,9927,4415,4415,9920,4409,4415,0,9920,4413,9982,1277,9451,9927,9923,9927,2367,2367,9920,2361,2367,9920,0,2365,8130,1277,8130,8130,8130,8130,63,63,6205,61,63,4413,2365,0]⟩
def directions218 : Array Nat := #[1126,15104,6928,1095,1219,6168,9088,47,6200,57,9152,9920,9920,61]

def row (rows : Array Nat) (i : Nat) : Nat := rows[i]?.getD 0

def arc (rows : Array Nat) (i j : Nat) : Bool := (row rows i).testBit j

def fork (rows : Array Nat) (i j k : Nat) : Bool :=
  (arc rows i j && arc rows i k) ||
  (arc rows j i && arc rows j k) ||
  (arc rows k i && arc rows k j)

def oriented (H : Family) (rows : Array Nat) (arcs holes : Nat) : Bool :=
  let vs := List.range H.order
  let triples := increasing H.order
  rows.size == H.order &&
  vs.all (fun i => row rows i < 2^H.order && !arc rows i i &&
    vs.all (fun j => !(arc rows i j && arc rows j i))) &&
  (vs.flatMap (fun i => vs.filter (fun j => arc rows i j))).length == arcs &&
  triples.all (fun (i,j,k) => !edge H i j k || !fork rows i j k) &&
  (triples.filter (fun (i,j,k) => !edge H i j k && !fork rows i j k)).length == holes

theorem ordinary_checked : valid ordinary218 218 0 = true := by decide +kernel

theorem directions_checked : oriented ordinary218 directions218 67 18 = true := by decide +kernel

theorem sharp_witness : ∃ (H : Family) (rows : Array Nat),
    H.order = 14 ∧ valid H 218 0 = true ∧ oriented H rows 67 18 = true :=
  ⟨ordinary218, directions218, rfl, ordinary_checked, directions_checked⟩

end
end FleetHelpers.H18SharpWitness

#print axioms FleetHelpers.H18SharpWitness.ordinary_checked
#print axioms FleetHelpers.H18SharpWitness.directions_checked
#print axioms FleetHelpers.H18SharpWitness.sharp_witness
