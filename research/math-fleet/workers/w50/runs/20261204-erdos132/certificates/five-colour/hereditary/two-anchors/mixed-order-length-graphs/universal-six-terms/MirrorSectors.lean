import MirrorSieve

namespace Erdos132.MirrorSectors

structure Witness where
  n : Nat
  a : Nat
  h : Nat
  i : Nat
  j : Nat
deriving DecidableEq, Repr

def witnesses : List Witness := [⟨12,1,5,5,2⟩,⟨18,1,7,5,1⟩,⟨18,2,5,5,1⟩,⟨24,1,11,5,1⟩,⟨30,2,7,5,1⟩,⟨30,3,11,3,2⟩,⟨42,3,13,5,2⟩]

/-- A minus sign is translated by a half-turn in the even joint modulus. -/
def sites (n a : Nat) : List (List Nat) :=
  let Y := [a,2*a+n/2]
  [[],[0],[n/6],[a],Y,Y++[3*a]]

def pair (s : List (List Nat)) (n i j : Nat) : List Nat :=
  s.getD i [] ++ ((s.getD j []).map (fun e => e+n/2))

/-- Exponent of a cosine after folding to the nonnegative half-turn. -/
def fold (n h u v : Nat) : Nat :=
  let a := (h*u)%n
  let b := (h*v)%n
  let k := (a+n-b)%n
  min k (n-k)

def frequencies (w : List Nat) (n h k : Nat) : Nat :=
  (w.flatMap (fun u => w.map (fold n h u))).count k

/-- Integer lower and upper bounds on 2*cos(2*pi*k/n). The boundaries are
0, 60, 90, 120 and 180 degrees, where the doubled cosine is 2,1,0,-1,-2. -/
def lo (n k : Nat) : Int :=
  if k=0 then 2 else if 6*k≤n then 1 else if 4*k≤n then 0
  else if 3*k≤n then -1 else -2

def hi (n k : Nat) : Int :=
  if n≤2*k then -2 else if n≤3*k then -1 else if n≤4*k then 0
  else if n≤6*k then 1 else 2

def gap (w : Witness) : Int :=
  let s := sites w.n w.a
  let other := pair s w.n w.i w.j
  let diameter := pair s w.n 4 2
  ((List.range (w.n/2+1)).map fun k =>
    let c := (frequencies other w.n w.h k : Int) - frequencies diameter w.n w.h k
    c * (if 0 ≤ c then lo w.n k else hi w.n k)).sum

theorem complete :
    witnesses.map (fun w => (w.n,w.a)) = Erdos132.MirrorSieve.seven := by decide +kernel

theorem actual_witnesses : witnesses.all (fun w =>
    Nat.gcd w.h w.n == 1 && decide (w.j < w.i ∧ w.i < 6) &&
      decide (2 ≤ gap w)) = true := by decide +kernel

theorem exact_doubled_gaps : witnesses.map gap = [8,6,10,8,8,2,2] := by decide +kernel

#print axioms complete
#print axioms actual_witnesses
#print axioms exact_doubled_gaps

end Erdos132.MirrorSectors
