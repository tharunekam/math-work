import Mathlib

namespace Erdos132.ElevenCircularTable

/-- Parameters for a regular host and one split residue field. -/
structure Host where
  n : Nat
  p : Nat
  root : Nat
  maximum : Nat
deriving Repr, DecidableEq

def hosts : List Host :=
  [⟨11,67,3,10⟩,⟨12,73,7,10⟩,⟨13,53,4,9⟩,⟨14,29,2,10⟩,
   ⟨15,31,3,8⟩,⟨16,97,19,5⟩,⟨17,103,3,4⟩]

def powMod (p a : Nat) : Nat → Nat
  | 0 => 1 % p
  | n+1 => (powMod p a n * a) % p

def trace (h : Host) (k : Nat) : Nat :=
  (powMod h.p h.root (k % (2*h.n)) +
   powMod h.p h.root ((2*h.n-k%(2*h.n))%(2*h.n))) % h.p

def old (h : Host) : List Nat :=
  (List.range (h.n/2)).map fun k => (2+h.p-trace h (2*(k+1))) % h.p

def powersOK (h : Host) : Bool :=
  decide (1<h.p) && (List.range (h.p-2)).all (fun k => h.p%(k+2)!=0) &&
    powMod h.p h.root (2*h.n)==1 &&
    (List.range (2*h.n-1)).all (fun k => powMod h.p h.root (k+1)!=1)

def countBound (h : Host) (t : Nat) (projection chords : List Nat) : Nat :=
  let spoke := projection.map fun z => (1+t*t+h.p*h.p-t*z)%h.p
  let freq := (spoke.filter (fun v => !chords.contains v)).eraseDups.map
    (fun v => spoke.count v)
  (spoke.filter chords.contains).length +
    ((freq.mergeSort (fun a b => decide (a≥b))).take (8-h.n/2)).sum

def maximumAt (h : Host) (axis : Nat) : Nat :=
  let proj := (List.range h.n).map fun a => trace h (2*a+2*h.n-axis)
  let chords := old h
  ((List.range (h.p-1)).map (fun k =>
    let t := k+1
    if (t==1 && axis%2==0) || (t==h.p-1 && (h.n+axis)%2==0) then 0
    else countBound h t proj chords)).foldl max 0

def verify (h : Host) : Bool :=
  powersOK h && (old h).eraseDups.length==h.n/2 && !(old h).contains 0 &&
    max (maximumAt h 0) (maximumAt h 1)==h.maximum && decide (h.maximum<11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_hosts : hosts.all verify = true := by decide +kernel

#print axioms all_hosts
end Erdos132.ElevenCircularTable
