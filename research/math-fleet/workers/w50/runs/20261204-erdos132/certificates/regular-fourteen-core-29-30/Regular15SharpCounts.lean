import Init

namespace Erdos132.RegularFifteenCoreCounts

/-- The integral power basis of T=2cos(pi/15). -/
structure Quartic where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace Quartic

def constant (a : Int) : Quartic := ⟨a,0,0,0⟩
def add (x y : Quartic) : Quartic := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def sub (x y : Quartic) : Quartic := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def timesT (x : Quartic) : Quartic := ⟨-x.d,x.a+4*x.d,x.b+4*x.d,x.c-x.d⟩
def scale (q : Int) (x : Quartic) : Quartic := ⟨q*x.a,q*x.b,q*x.c,q*x.d⟩
def mul (x y : Quartic) : Quartic :=
  add (scale y.a x) (timesT (add (scale y.b x)
    (timesT (add (scale y.c x) (timesT (scale y.d x))))))
def sq (x : Quartic) := mul x x

def minor (x y z : Quartic) : Int :=
  x.b*(y.c*z.d-y.d*z.c)-y.b*(x.c*z.d-x.d*z.c)+z.b*(x.c*y.d-x.d*y.c)

def norm (x : Quartic) : Int :=
  let v := timesT x
  let w := timesT v
  let t := timesT w
  x.a*minor v w t-v.a*minor x w t+w.a*minor x v t-t.a*minor x v w

end Quartic

open Quartic

def old : List Quartic := [⟨4,0,-1,0⟩,⟨1,-4,0,1⟩,⟨3,3,0,-1⟩,⟨0,3,1,-1⟩,⟨3,0,0,0⟩,⟨2,-3,0,1⟩,⟨2,1,0,0⟩]
def traces : List Quartic := [⟨2,0,0,0⟩,⟨-2,0,1,0⟩,⟨1,4,0,-1⟩,⟨-1,-3,0,1⟩,⟨2,-3,-1,1⟩,⟨-1,0,0,0⟩,⟨0,3,0,-1⟩,⟨0,-1,0,0⟩]
def candidates : List Quartic := [⟨0,1,0,0⟩,⟨4,4,-1,-1⟩,⟨0,-3,0,1⟩,⟨-1,-3,0,1⟩,⟨-2,3,1,-1⟩,⟨-1,1,1,0⟩,⟨2,0,-1,0⟩,⟨2,-7,-1,2⟩,⟨1,3,0,-1⟩,⟨0,3,0,-1⟩,⟨-1,-4,0,1⟩,⟨-1,2,1,-1⟩]
def phi : Quartic := ⟨0,-3,0,1⟩
def phiConj : Quartic := ⟨1,3,0,-1⟩

def recorded (x z : Quartic) : Bool := candidates.any fun b => decide (x=mul z b)

def twoHits (u v l m : Quartic) : Bool :=
  let x := sub l m
  let z := sub v u
  let p := add (sub (sq x) (mul u (mul x z))) (mul (sub (constant 1) l) (sq z))
  decide (u=v ∨ l=m ∨ p.norm≠0 ∨ sq x=sq z) ||
    (recorded x z && recorded z x)

def pinsPass (i : Nat) : Bool :=
  let u := (traces[i]?).getD (constant 0)
  traces.all fun v => old.all fun l => old.all fun m => twoHits u v l m

def ratioHit (x z w l : Quartic) : Bool :=
  let num := sub (add x z) (mul l z)
  let den := mul z w
  decide (x=z ∨ (sub (mul (sq num) z) (mul x (sq den))).norm≠0) ||
    recorded num den

def ratiosPass (i : Nat) : Bool :=
  let x := (old[i]?).getD (constant 0)
  old.all fun z => traces.all fun w => old.all fun l => ratioHit x z w l

def oldOffsets (mask : Nat) : List Quartic :=
  ((List.range 7).filter fun i => decide ((mask/2^i)%2=1)).map
      fun i => (old[i]?).getD (constant 0)

def palette (b : Quartic) (mask : Nat) (center : Bool) : List Quartic :=
  let b2 := sq b
  let spokes := traces.map fun w => sub (add (constant 1) b2) (mul b w)
  let radial := if center then [constant 1,b2] else []
  let xs := old ++ spokes ++ (oldOffsets mask).map (mul b2) ++ radial
  xs.foldl (fun ys x => if ys.any (fun y => decide (x=y)) then ys else x::ys) []

def separated (v : List Quartic) : Bool :=
  v.all fun x => v.all fun y => decide (x=y ∨ (sub x y).norm ≠ 0)

def minimalFour : List Nat := [7,29,36,42,57,76,86,97,114]
def minimalSix : List Nat := [31,57,86,93,115,122]
def allFive : List Nat := [15,31,36,47,57,59,61,63,77,86,87,93,94,95,99,103,106,109,110,111,115,118,119,121,122,123,125,126,127]

def enough (b : Quartic) (mask : Nat) (center : Bool) : Bool :=
  let vals := palette b mask center
  decide (15≤vals.length) && separated vals

def testCandidate (i : Nat) : Bool :=
  let b := (candidates[i]?).getD (constant 0)
  (minimalFour.all fun mask => enough b mask true) &&
  (minimalSix.all fun mask => enough b mask false) &&
  (allFive.all fun mask => enough b mask false ||
      decide (mask=36 ∧ (b=phi ∨ b=phiConj)))

def extreme (b : Quartic) : Bool :=
  let vals := palette b 36 false
  decide (vals.length=14) && separated vals

def combinations : List Nat → Nat → List (List Nat)
  | [], 0 => [[]]
  | [], .succ _ => []
  | _::_, 0 => [[]]
  | a::as, k+1 => ((combinations as k).map (fun xs => a::xs)) ++ combinations as (k+1)

def offsetMask (sites : List Nat) : Nat :=
  let labels := sites.flatMap fun i => (sites.filter fun j => decide (j<i)).map fun j =>
    let d := i-j
    min d (15-d)-1
  (List.range 7).foldl (fun mask i => if labels.contains i then mask+2^i else mask) 0

def comboCheck (first k : Nat) : Bool :=
  let rest := (List.range 15).filter (fun j => decide (first<j))
  (combinations rest (k-1)).all fun tail =>
    let M := offsetMask (first::tail)
    if k=5 then allFive.contains M
    else (if k=4 then minimalFour else minimalSix).any fun m => decide ((m &&& M)=m)

def combos (first : Nat) : Bool :=
  comboCheck first 4 && comboCheck first 5 && comboCheck first 6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem pin_0 : pinsPass 0=true := by decide +kernel
theorem pin_1 : pinsPass 1=true := by decide +kernel
theorem pin_2 : pinsPass 2=true := by decide +kernel
theorem pin_3 : pinsPass 3=true := by decide +kernel
theorem pin_4 : pinsPass 4=true := by decide +kernel
theorem pin_5 : pinsPass 5=true := by decide +kernel
theorem pin_6 : pinsPass 6=true := by decide +kernel
theorem pin_7 : pinsPass 7=true := by decide +kernel
theorem ratio_0 : ratiosPass 0=true := by decide +kernel
theorem ratio_1 : ratiosPass 1=true := by decide +kernel
theorem ratio_2 : ratiosPass 2=true := by decide +kernel
theorem ratio_3 : ratiosPass 3=true := by decide +kernel
theorem ratio_4 : ratiosPass 4=true := by decide +kernel
theorem ratio_5 : ratiosPass 5=true := by decide +kernel
theorem ratio_6 : ratiosPass 6=true := by decide +kernel
theorem candidate_0 : testCandidate 0=true := by decide +kernel
theorem candidate_1 : testCandidate 1=true := by decide +kernel
theorem candidate_2 : testCandidate 2=true := by decide +kernel
theorem candidate_3 : testCandidate 3=true := by decide +kernel
theorem candidate_4 : testCandidate 4=true := by decide +kernel
theorem candidate_5 : testCandidate 5=true := by decide +kernel
theorem candidate_6 : testCandidate 6=true := by decide +kernel
theorem candidate_7 : testCandidate 7=true := by decide +kernel
theorem candidate_8 : testCandidate 8=true := by decide +kernel
theorem candidate_9 : testCandidate 9=true := by decide +kernel
theorem candidate_10 : testCandidate 10=true := by decide +kernel
theorem candidate_11 : testCandidate 11=true := by decide +kernel
theorem combo_0 : combos 0=true := by decide +kernel
theorem combo_1 : combos 1=true := by decide +kernel
theorem combo_2 : combos 2=true := by decide +kernel
theorem combo_3 : combos 3=true := by decide +kernel
theorem combo_4 : combos 4=true := by decide +kernel
theorem combo_5 : combos 5=true := by decide +kernel
theorem combo_6 : combos 6=true := by decide +kernel
theorem combo_7 : combos 7=true := by decide +kernel
theorem combo_8 : combos 8=true := by decide +kernel
theorem combo_9 : combos 9=true := by decide +kernel
theorem combo_10 : combos 10=true := by decide +kernel
theorem combo_11 : combos 11=true := by decide +kernel
theorem combo_12 : combos 12=true := by decide +kernel
theorem combo_13 : combos 13=true := by decide +kernel
theorem combo_14 : combos 14=true := by decide +kernel
theorem sharp : extreme phi=true ∧ extreme phiConj=true := by decide +kernel

#print axioms pin_0
#print axioms pin_1
#print axioms pin_2
#print axioms pin_3
#print axioms pin_4
#print axioms pin_5
#print axioms pin_6
#print axioms pin_7
#print axioms ratio_0
#print axioms ratio_1
#print axioms ratio_2
#print axioms ratio_3
#print axioms ratio_4
#print axioms ratio_5
#print axioms ratio_6
#print axioms candidate_0
#print axioms candidate_1
#print axioms candidate_2
#print axioms candidate_3
#print axioms candidate_4
#print axioms candidate_5
#print axioms candidate_6
#print axioms candidate_7
#print axioms candidate_8
#print axioms candidate_9
#print axioms candidate_10
#print axioms candidate_11
#print axioms combo_0
#print axioms combo_1
#print axioms combo_2
#print axioms combo_3
#print axioms combo_4
#print axioms combo_5
#print axioms combo_6
#print axioms combo_7
#print axioms combo_8
#print axioms combo_9
#print axioms combo_10
#print axioms combo_11
#print axioms combo_12
#print axioms combo_13
#print axioms combo_14
#print axioms sharp

end Erdos132.RegularFifteenCoreCounts
