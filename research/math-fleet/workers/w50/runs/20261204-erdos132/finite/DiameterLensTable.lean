module
prelude
public import Init
public section

namespace Erdos132.DiameterLens
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000

@[expose] def palette : List Int := [1,3,4,7,9]

structure Position where
  left : Int
  right : Int
  x : Int
  h : Int
  sign : Int
deriving Inhabited, BEq, DecidableEq

/-- The two endpoint distances determine the horizontal coordinate and squared altitude. -/
@[expose] def positions : List Position := palette.flatMap fun a => palette.flatMap fun b =>
  let x := 9+a-b
  let h := 36*a-x*x
  if h<0 then [] else
    (if h=0 then [0] else [-1,1] : List Int).map fun s => ⟨a,b,x,h,s⟩

@[expose] def realizes (p q : Position) (d : Int) : Bool :=
  let z := (p.x-q.x)*(p.x-q.x)+p.h+q.h-36*d
  z*z == 4*p.h*q.h && z.sign == p.sign*q.sign

/-- Each row records five neighbour sets in palette order. -/
@[expose] def masks : List (List Nat) := [
  [8294,13375488,201326592,3298534883328,0],
  [262177,67117060,1099515822144,8912896,134217728],
  [524353,134225922,2199031644192,4456448,67108864],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [71573507,1099511627840,8388612,134742016,0],
  [143138821,2199023255584,4194306,67371008,0],
  [2048,0,0,0,34359738368],
  [4096,0,0,0,17179869184],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [128,1,17179869184,0,32768],
  [256,1,34359738368,0,16384],
  [12583009,51740934150,786432,3298534883328,0],
  [17179869184,0,0,0,4096],
  [34359738368,0,0,0,2048],
  [0,0,0,131072,0],
  [0,0,0,65536,0],
  [1099578736674,4194305,8192,68,8388608],
  [2199157473348,8388609,8192,34,4194304],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [67117088,8650753,1099511627842,134217732,524288],
  [134225984,4718593,2199023255588,67108866,262144],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [1099516084256,8194,1,8388672,4],
  [2199032168512,8196,1,4194336,2],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [16384,8192,2048,0,256],
  [32768,8192,4096,0,128],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [0,0,0,0,0],
  [67371008,32,4194306,8193,0],
  [134742016,64,8388612,8193,0]
]

@[expose] def bit (i j c : Nat) : Bool := (((masks.getD i []).getD c 0)/2^j)%2 == 1
@[expose] def agrees (i : Nat) : Bool := (List.range 42).all fun j =>
  (List.range 5).all fun c => bit i j c ==
    realizes (positions.getD i default) (positions.getD j default) (palette.getD c 0)

theorem position_count : positions.length=42 := by decide +kernel

@[expose] def adjacent (i j : Nat) : Bool := (List.range 5).any (bit i j)
@[expose] def neighbours (i : Nat) : List Nat := (List.range 42).filter (adjacent i)
@[expose] def core : List Nat := (List.range 42).filter fun i => 8 ≤ (neighbours i).length
theorem core_eq : core = [0,1,2,5,6,13,18,19,22,23,26,27] := by decide +kernel

@[expose] def nineChoices : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => nineChoices (n+1) xs ++ (nineChoices n xs).map (x::·)

@[expose] def clique : List Nat → Bool
  | [] => true
  | i::is => is.all (adjacent i) && clique is

@[expose] def fours : List Nat → Nat
  | [] => 0
  | i::is =>
    let p := positions.getD i default
    (if p.left=4 then 1 else 0) + (if p.right=4 then 1 else 0) +
      (is.filter (fun j => bit i j 2)).length + fours is

/-- Choosing nine of the twelve high-degree vertices gives exactly twenty cliques. -/
theorem twenty_cliques : ((nineChoices 9 core).filter clique).length=20 := by
  rw [core_eq]
  decide +kernel

/-- Every one of those cliques contributes exactly ten unordered edges of squared length four,
including its edges to the two diameter endpoints. -/
theorem four_multiplicity : ((nineChoices 9 core).filter clique).all (fun ws => fours ws == 10) = true := by
  rw [core_eq]
  decide +kernel

end Erdos132.DiameterLens
#print axioms Erdos132.DiameterLens.position_count
#print axioms Erdos132.DiameterLens.core_eq
#print axioms Erdos132.DiameterLens.twenty_cliques
#print axioms Erdos132.DiameterLens.four_multiplicity
