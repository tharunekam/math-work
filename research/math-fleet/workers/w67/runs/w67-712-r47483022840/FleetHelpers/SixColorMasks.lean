import Std

namespace FleetHelpers.SixColorMasks

def labels : List Nat := List.range 6

/-- Bits numbered in lexicographic order on the twelve cross-pair
unordered edges. The three missing pairs are 01, 23, and 45. -/
def index (a b : Nat) : Nat :=
  match a with
  | 0 => b-2
  | 1 => b+2
  | 2 => b+4
  | 3 => b+6
  | _ => 12

def out (m i j : Nat) : Bool :=
  if i/2 == j/2 then false
  else if i<j then m.testBit (index i j) else !(m.testBit (index j i))

/-- Maximal pattern compatible with the orientation. It includes every
source-free simple triple. -/
def allowed (m i j k : Nat) : Bool :=
  if i == j then out m i k
  else if i == k then out m i j
  else if j == k then out m j i
  else !((out m i j && out m i k) || (out m j i && out m j k) || (out m k i && out m k j))

def balanced (m : Nat) : Bool :=
  labels.all fun i => (labels.filter (out m i)).length == 2

/-- All ordered quadruples, including repetitions. -/
def safe (m : Nat) : Bool :=
  labels.all fun i => labels.all fun j => labels.all fun k =>
    !(allowed m i j k) || labels.all fun l =>
      !(allowed m i j l && allowed m i k l && allowed m j k l)

def good (m : Nat) : Bool := balanced m && safe m

def orderedEdges (m : Nat) : Nat :=
  (labels.map fun i => (labels.map fun j => (labels.filter (allowed m i j)).length).sum).sum

def symmetric (m : Nat) : Bool :=
  labels.all fun i => labels.all fun j => labels.all fun k =>
    (allowed m i j k == allowed m j i k) && (allowed m i j k == allowed m i k j)

def pureBlocks (m : Nat) : Bool :=
  (List.range 3).all fun a => (List.range 3).all fun b => a == b ||
    (List.range 2).all fun i => (List.range 2).all fun j =>
      out m (2*a+i) (2*b+j) == out m (2*a) (2*b)

def winners : List Nat := [204,412,457,604,709,1196,1226,1849,1939,2156,2246,2869,2899,3386,3491,3638,3683,3891]

def testChunk (k : Nat) : Bool :=
  (List.range 32).all fun i =>
    let m := k*32+i
    good m == winners.contains m

def testPage (p : Nat) : Bool := (List.range 8).all fun k => testChunk (p*8+k)

end FleetHelpers.SixColorMasks
