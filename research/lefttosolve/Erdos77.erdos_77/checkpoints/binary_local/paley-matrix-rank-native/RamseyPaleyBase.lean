module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Basic

@[expose] public section
namespace Erdos77PaleyBase

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def red (x y : Nat) : Bool := [1,2,4,8,9,13,15,16].contains ((x+17-y)%17)
def core : List Nat := [0,1,3,7,8]
def outside := (List.range 17).filter (fun v => !(core.contains v))
def mask (v : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (if red v x then 1 else 0)+2*mask v xs

def edgePairs : List Nat → List (Nat × Nat)
  | [] => []
  | x::xs => xs.map (fun y => (x,y)) ++ edgePairs xs

def witnessSet (e : Nat × Nat) := outside.filter (fun v =>
  let c:=red e.1 e.2
  red v e.1 == c && red v e.2 == c)

def witnesses : List (Nat × Nat) := [(0,1),(0,3),(1,3),(0,7),(1,7),(3,7),(0,8),(1,8),(3,8),(7,8)]
def dual2 : List Nat := [1,1,1,1,1,1,1,1,0,0,1,0]
def primal2 : List Nat := [0,1,2,1,1,0,1,2,0,1]

def dualUse (e : Nat × Nat) : Nat :=
  ((outside.zip dual2).filter (fun p => (witnessSet e).contains p.1)).map Prod.snd |>.sum
def coverage (v : Nat) : Nat :=
  ((witnesses.zip primal2).filter (fun p => (witnessSet p.1).contains v)).map Prod.snd |>.sum

/-- The chosen five vertices are old-triangle-free in both colors. -/
theorem old_core_avoids : (edgePairs core).all (fun e =>
    core.all (fun x => x==e.1 || x==e.2 ||
      !(red e.1 x == red e.1 e.2 && red e.2 x == red e.1 e.2)))=true := by decide +kernel

/-- Exact twelve bit profiles in increasing order of outside vertex. -/
theorem exact_masks : outside.map (fun v => mask v core)=[7,21,14,24,27,18,12,20,1,2,9,31] := by decide +kernel

theorem separates_twelve : (outside.map (fun v => mask v core)).eraseDups.length=12 ∧
    ((outside.map (fun v => mask v core)).filter (fun m => m != 0 && m != 31)).length=11 := by
  rw [exact_masks]
  decide +kernel

/-- The ten listed and priced pairs are precisely the old clique witnesses. -/
theorem all_ten_pairs : witnesses.eraseDups.length=10 ∧
    (edgePairs core).all witnesses.contains=true ∧ (edgePairs core).length=10 := by decide +kernel

/-- Equal objective with feasible primal and dual weights, in half units. -/
theorem exact_cover_certificate : primal2.sum=9 ∧ dual2.sum=9 ∧
    outside.map coverage=[2,2,2,2,2,2,2,2,3,2,2,4] ∧ witnesses.map dualUse=[2,2,2,2,2,2,2,2,1,2] ∧
    outside.all (fun v => decide (2≤coverage v))=true ∧
    witnesses.all (fun e => decide (dualUse e≤2))=true := by decide +kernel

end Erdos77PaleyBase

#print axioms Erdos77PaleyBase.old_core_avoids
#print axioms Erdos77PaleyBase.exact_masks
#print axioms Erdos77PaleyBase.separates_twelve
#print axioms Erdos77PaleyBase.all_ten_pairs
#print axioms Erdos77PaleyBase.exact_cover_certificate

