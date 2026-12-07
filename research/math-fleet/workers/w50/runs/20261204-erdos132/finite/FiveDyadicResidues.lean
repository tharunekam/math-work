import Init

namespace Erdos132.FiveDyadicResidues
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

/-- Ten unordered pairs in lexicographic order, with all diagonal entries zero. -/
def edge (mask i j : Nat) : Nat :=
  let lo := min i j
  let hi := max i j
  if lo=hi then 0 else
    let index := lo*(9-lo)/2+(hi-lo-1)
    if mask.testBit index then 1 else 0

abbrev Triple := Nat × Nat × Nat
def triangles : List Triple :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),
   (1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def mono (mask colour : Nat) : Triple → Bool
  | (a,b,c) => edge mask a b==colour && edge mask a c==colour && edge mask b c==colour

def correct_spokes (mask : Nat) : Triple → Bool
  | (a,b,c) => (List.range 5).all fun v =>
      v==a || v==b || v==c || edge mask a v+edge mask b v+edge mask c v==2

def eligible (mask : Nat) : Bool :=
  let fixed := triangles.filter (mono mask 0)
  !(triangles.any (mono mask 1)) && decide (fixed.length≤1) && fixed.all (correct_spokes mask)

def gram (mask i j : Nat) : Int := (edge mask 0 i : Int)+(edge mask 0 j : Int)-(edge mask i j : Int)

def three (a b c d e f g h i : Int) : Int := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def determinant (mask : Nat) : Int :=
  let g := gram mask
  let minor (i j k : Nat) :=
    three (g 2 i) (g 2 j) (g 2 k) (g 3 i) (g 3 j) (g 3 k) (g 4 i) (g 4 j) (g 4 k)
  g 1 1*minor 2 3 4-g 1 2*minor 1 3 4+g 1 3*minor 1 2 4-g 1 4*minor 1 2 3

def passes (mask : Nat) : Bool :=
  !eligible mask || determinant mask==1 || determinant mask==5

/-- A pair of five-bit indices enumerates all 1,024 possible marked graphs. -/
theorem all_graphs : ∀ page offset : Fin 32, passes (32*page.val+offset.val)=true := by decide

/-- The two natural labellings use the four consecutive path edges,
and the cycle adds the closing edge 04. -/
theorem path_and_cycle : determinant 657=1 ∧ determinant 665=5 := by decide

end Erdos132.FiveDyadicResidues
#print axioms Erdos132.FiveDyadicResidues.all_graphs
#print axioms Erdos132.FiveDyadicResidues.path_and_cycle
