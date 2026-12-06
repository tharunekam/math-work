import W51BitParallel

/-! Enumerate finite western starts by their first W boundary readings.
Every even reading is black; the W/2 odd readings index parallel lanes.
The initial row is reconstructed one column at a time, then simulated
forward. The sponsor's ZeroBoundaryLanes uses a running xor along
anti-diagonals; DeathTimes supplies the width-60 lower witness. -/
namespace W51.EvenWallCheck

open W51.BitParallel

def cell : List Nat → Nat → Nat
  | [],_ => 0
  | x::_,0 => x
  | _::xs,j+1 => cell xs j

def mix : List Nat → List Nat → List Nat → List Nat
  | [],_,_ => []
  | a::as,bs,cs => (a ^^^ (bs.headD 0 ||| cs.headD 0)) :: mix as bs.tail cs.tail

def sweep (previous current : List Nat) := mix current.tail current previous

def reconstruct : Nat → List Nat → List Nat → List Nat
  | 0,_,_ => []
  | k+1,inner,cur => cur.headD 0 :: reconstruct k cur (sweep inner cur)

def initialTrace (W n c : Nat) : List Nat :=
  let patterns := (List.range n).map (inputPlane n)
  (List.range W).map (fun t =>
    if t%2=0 then mask n else if t/2<n then patterns.getD (t/2) 0
    else if c.testBit (t/2-n) then mask n else 0)

def initialRow (W K n c : Nat) : List Nat :=
  reconstruct W [] (initialTrace W n c) ++ List.replicate (K-W) 0

def lastMask : Nat → Nat → List Nat → Nat → Nat
  | 0,_,_,live => live
  | k+1,t,x,live =>
    let next := if t%2=0 then live &&& x.headD 0 else live
    if next=0 then 0 else lastMask k (t+1) (sweep (0::x) x) next

def check (W K n c : Nat) := decide (lastMask K 0 (initialRow W K n c) (mask n)=0)

/-- Direct scalar forward check of the sponsor's known extremal
lower-bound witness, independent of any enumerating code. -/
def wallStep (n : Nat) := (n >>> 1) ^^^ (n ||| (2*n))

def scalar (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => wallStep (scalar n t)

def sponsor60 : Nat := 0xe77a4e77b8f99b5

set_option maxRecDepth 16000 in
theorem lower_114 : (∀ i : Fin 57, (scalar sponsor60 (2*i.val)).testBit 0=true) ∧
    (scalar sponsor60 114).testBit 0=false ∧ sponsor60<2^60 := by decide +kernel

set_option maxRecDepth 16000 in
theorem pilot : (∀ c : Fin 4, check 12 31 4 c.val=true) ∧
    (∀ c : Fin 4, check 16 33 6 c.val=true) := by decide +kernel

#print axioms lower_114
#print axioms pilot
end W51.EvenWallCheck
