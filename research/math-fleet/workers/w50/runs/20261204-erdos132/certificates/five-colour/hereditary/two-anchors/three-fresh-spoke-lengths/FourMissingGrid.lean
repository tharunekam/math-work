import Init

namespace Erdos132.FourMissingGrid

def orders : List Nat := [13,14,15,16,18,20,22,24,30]

def vulnerable : Nat→List (List Nat)
  | 13 => [[4],[3],[6]]
  | 14 => [[8],[3]]
  | 15 => [[5],[3]]
  | 16 => [[8],[4]]
  | 18 => [[6,9],[3],[4,5],[6,7],[5,6]]
  | 20 => [[5],[3],[6]]
  | 22 => [[8],[3]]
  | 24 => [[4,7],[3],[6],[5,8],[4,5]]
  | 30 => [[4],[3],[5],[7,8]]
  | _ => []

def internalCap : Nat→Nat
  | 13 => 2
  | 14 => 4
  | 15 => 4
  | 16 => 3
  | 18 => 6
  | 20 => 5
  | 22 => 3
  | 24 => 8
  | 30 => 9
  | _ => 0

def hole (a b c i : Nat) : Bool := i==0 || i==a || i==b || i==c

def eligible (m a b c i : Nat) : Bool :=
  !hole a b c i && (List.range m).all (fun d=>
    let hit:=fun j=>hole a b c ((i+d*j)%m)
    !(Nat.gcd d m==1) || hit 1 || hit 2 || (vulnerable m).any (fun s=>s.all hit))

def bound (m a b c : Nat) : Nat :=
  ((List.range m).filter (eligible m a b c)).length+4+internalCap m

def atOrder (m : Nat) : Bool := (List.range m).all (fun a=>
  (List.range m).all (fun b=>(List.range m).all (fun c=>
    if 0<a ∧ a<b ∧ b<c then decide (bound m a b c<m) else true)))

set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem checked13 : atOrder 13=true := by decide +kernel
theorem checked14 : atOrder 14=true := by decide +kernel
theorem checked15 : atOrder 15=true := by decide +kernel
theorem checked16 : atOrder 16=true := by decide +kernel
theorem checked18 : atOrder 18=true := by decide +kernel
theorem checked20 : atOrder 20=true := by decide +kernel
theorem checked22 : atOrder 22=true := by decide +kernel
theorem checked24 : atOrder 24=true := by decide +kernel
theorem checked30 : atOrder 30=true := by decide +kernel

end Erdos132.FourMissingGrid
#print axioms Erdos132.FourMissingGrid.checked13
#print axioms Erdos132.FourMissingGrid.checked14
#print axioms Erdos132.FourMissingGrid.checked15
#print axioms Erdos132.FourMissingGrid.checked16
#print axioms Erdos132.FourMissingGrid.checked18
#print axioms Erdos132.FourMissingGrid.checked20
#print axioms Erdos132.FourMissingGrid.checked22
#print axioms Erdos132.FourMissingGrid.checked24
#print axioms Erdos132.FourMissingGrid.checked30
