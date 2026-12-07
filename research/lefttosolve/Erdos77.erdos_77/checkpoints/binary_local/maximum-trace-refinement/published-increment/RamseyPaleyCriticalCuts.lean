prelude
import Init.Data.List.Lemmas
import Init.Data.List.Erase
import Init.Data.List.Range
import Init.Data.Nat.Div.Lemmas

namespace Erdos77PaleyCuts

set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Increasing k-subsets of the input, in lexicographic order. -/
def choose : List Nat → Nat → List (List Nat)
  | [],0 => [[]]
  | [],_+1 => []
  | _::_,0 => [[]]
  | x::xs,k+1 => (choose xs k).map (x::·) ++ choose xs (k+1)

def red (x y : Nat) : Bool := [1,2,4,8,9,13,15,16].contains ((x+17-y)%17)

def pairs (p : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | x::xs => xs.all (p x) && pairs p xs

def mono (v : List Nat) : Bool :=
  pairs red v || pairs (fun x y => !(red x y)) v

def old (v : List Nat) : Bool := (choose v 3).all (fun t => !(mono t))

def vertices := List.range 17

def outside (M : List Nat) := vertices.filter (fun v => !(M.contains v))

def profile (v : Nat) (M : List Nat) : List Bool := M.map (red v)

def separates (M : List Nat) : Bool :=
  let rows := (outside M).map (fun v => profile v M)
  rows.eraseDups.length == 12 &&
    (rows.filter (fun r => r.contains true && r.contains false)).length == 11

/-- Check the complete layer of five-subsets with minimum m. -/
def layer (m : Nat) : Nat × Bool :=
  let rest := vertices.filter (fun i => decide (m<i))
  let copies := ((choose rest 4).map (m::·)).filter old
  (copies.length,copies.all separates)

private theorem layer0 : layer 0=(80,true) := by decide +kernel
private theorem layer1 : layer 1=(60,true) := by decide +kernel
private theorem layer2 : layer 2=(40,true) := by decide +kernel
private theorem layer3 : layer 3=(32,true) := by decide +kernel
private theorem layer4 : layer 4=(20,true) := by decide +kernel
private theorem layer5 : layer 5=(14,true) := by decide +kernel
private theorem layer6 : layer 6=(12,true) := by decide +kernel
private theorem layer7 : layer 7=(10,true) := by decide +kernel
private theorem layer8 : layer 8=(4,true) := by decide +kernel
private theorem layer9 : layer 9=(0,true) := by decide +kernel
private theorem layer10 : layer 10=(0,true) := by decide +kernel
private theorem layer11 : layer 11=(0,true) := by decide +kernel
private theorem layer12 : layer 12=(0,true) := by decide +kernel
private theorem layer13 : layer 13=(0,true) := by decide +kernel
private theorem layer14 : layer 14=(0,true) := by decide +kernel
private theorem layer15 : layer 15=(0,true) := by decide +kernel
private theorem layer16 : layer 16=(0,true) := by decide +kernel

/-- Complete finite results, with old critical copies partitioned by
least vertex. Every one of the 272 copies separates all 12 outsiders,
and exactly 11 outsiders have mixed incidence into that copy. -/
theorem all_critical_layers : vertices.map layer=[(80,true),(60,true),(40,true),(32,true),(20,true),(14,true),(12,true),(10,true),(4,true),(0,true),(0,true),(0,true),(0,true),(0,true),(0,true),(0,true),(0,true)] := by
  change [layer 0,layer 1,layer 2,layer 3,layer 4,layer 5,layer 6,layer 7,layer 8,layer 9,layer 10,layer 11,layer 12,layer 13,layer 14,layer 15,layer 16]=_
  rw [layer0,layer1,layer2,layer3,layer4,layer5,layer6,layer7,layer8,layer9,layer10,layer11,layer12,layer13,layer14,layer15,layer16]

theorem total_critical_copies : ((vertices.map layer).map Prod.fst).sum=272 := by
  rw [all_critical_layers]
  decide +kernel

theorem every_critical_profile : (vertices.map layer).all Prod.snd=true := by
  rw [all_critical_layers]
  decide +kernel

theorem no_monochromatic_four : (choose vertices 4).all (fun C => !(mono C))=true := by
  decide +kernel

end Erdos77PaleyCuts

#print axioms Erdos77PaleyCuts.all_critical_layers
#print axioms Erdos77PaleyCuts.total_critical_copies
#print axioms Erdos77PaleyCuts.every_critical_profile
#print axioms Erdos77PaleyCuts.no_monochromatic_four
