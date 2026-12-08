import Std

namespace Erdos132.SignedDifferenceGram

def signedDistance (word i j : Nat) : Int :=
  if i = j then 0 else
    let hi := max i j
    let lo := min i j
    if (word / (2 ^ (hi*(hi-1)/2+lo))) % 2 = 1 then 1 else -1

def gram (word i j : Nat) : Int :=
  signedDistance word 0 (i+1) + signedDistance word 0 (j+1) -
    signedDistance word (i+1) (j+1)

abbrev Triple := Nat × Nat × Nat

def triples : List Triple := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

def minor (word : Nat) (R C : Triple) : Int :=
  let (a,b,c) := R
  let (x,y,z) := C
  let g := gram word
  g a x * (g b y * g c z - g b z * g c y)
    - g a y * (g b x * g c z - g b z * g c x)
    + g a z * (g b x * g c y - g b y * g c x)

def divisor (word : Nat) : Nat :=
  ((triples.flatMap fun r => triples.map fun c => (minor word r c).natAbs)).foldl Nat.gcd 0

def allowed (word : Nat) : Bool :=
  [1,3,25].contains (divisor word)

def compatible7 (a b : Nat × Nat) : Bool :=
  let d := (((a.1+7)-b.1)*((a.2+7)-b.2)) % 7
  d == 1 || d == 6

def extension7 : List (Nat × Nat) :=
  ((List.range 7).flatMap fun x => (List.range 7).map fun y => (x,y)).filter
    (fun p => compatible7 p (0,0) && compatible7 p (1,1))

theorem seventh : extension7 = [(3,5),(5,3)] ∧ compatible7 (3,5) (5,3) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_five : (List.range 1024).all allowed = true := by decide +kernel

end Erdos132.SignedDifferenceGram

#print axioms Erdos132.SignedDifferenceGram.seventh
#print axioms Erdos132.SignedDifferenceGram.all_five
