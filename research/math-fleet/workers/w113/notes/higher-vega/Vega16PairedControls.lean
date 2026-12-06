import Init

namespace Vega16PairedControls
set_option maxRecDepth 8000
set_option maxHeartbeats 0

def rows : Array Nat := #[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
def pairs : Array (Nat × Nat) := #[(0,5),(1,4),(2,3),(6,7),(8,9),(10,13),(11,12),(14,15)]
def adj (i j : Nat) : Bool := (rows[i]?.getD 0).testBit j
def pair (i : Nat) : Nat × Nat := pairs[i]?.getD (0,0)
def mate (v : Nat) : Nat :=
  ((List.range 8).findSome? fun k =>
    let p := pair k
    if v = p.1 then some p.2 else if v = p.2 then some p.1 else none).getD 16

def signedEdges : List (Nat × Nat × Bool) :=
  [(0,1,false),(0,2,false),(1,3,true),(0,4,true),(1,4,true),(2,4,true),(4,5,false),
   (0,6,true),(1,6,true),(2,6,true),(5,6,true),(4,7,true),(5,7,true),(6,7,false)]

def physicalSign (i j : Nat) : Option Bool :=
  let a := adj (pair i).1 (pair j).1
  let b := adj (pair i).1 (pair j).2
  if a == b then none else some a

def plus (m i : Nat) : Bool := decide (i = 7) || m.testBit i
def frustrated (m : Nat) (e : Nat × Nat × Bool) : Bool :=
  (plus m e.1 == plus m e.2.1) == e.2.2

def masks : List Nat := [7,39,66,67,70,71,72,73,76,77,88,120]
def weighted : List (Nat × Nat) := [(7,2),(64,1),(70,1),(73,1),(79,1),(88,2)]
def dual : List (Nat × Nat × Bool) := [(2,4,true),(4,5,false),(2,6,true),(5,6,true)]

theorem original_involution :
    (List.range 16).all (fun i => decide (mate i < 16) && !(mate i == i) && (mate (mate i) == i)
      && (List.range 16).all (fun j => adj (mate i) (mate j) == adj i j)) = true := by decide

theorem original_paired_edges :
    (List.range 8).filter (fun i => adj (pair i).1 (pair i).2) = [0,1,4,6,7] ∧
    (List.range 8).all (fun i => (List.range i).all (fun j =>
      physicalSign j i == (signedEdges.find? (fun e => e.1 == j && e.2.1 == i)).map (fun e => e.2.2))) = true := by decide

theorem twelve_suffice :
    (List.range 128).all (fun m => masks.any (fun k =>
      signedEdges.all (fun e => !(frustrated k e) || frustrated m e))) = true := by decide

theorem six_uniform_sign_controls :
    weighted.length = 6 ∧ (weighted.map Prod.snd).sum = 8 ∧
    signedEdges.all (fun e => decide ((((weighted.filter (fun v => frustrated v.1 e)).map Prod.snd).sum) ≤ 2)) = true := by decide

theorem four_cycle_obstruction :
    dual.length = 4 ∧ dual.all (fun e => signedEdges.contains e) = true ∧
    (List.range 128).all (fun m => dual.any (frustrated m)) = true := by decide

theorem uniform_optimum_in_family :
    (List.range 128).all (fun m => decide (2 ≤ (signedEdges.filter (frustrated m)).length)) = true ∧
    (List.range 128).filter (fun m => (signedEdges.filter (frustrated m)).length == 2) = [7,88] := by decide

#print axioms original_involution
#print axioms original_paired_edges
#print axioms twelve_suffice
#print axioms six_uniform_sign_controls
#print axioms four_cycle_obstruction
#print axioms uniform_optimum_in_family
end Vega16PairedControls
