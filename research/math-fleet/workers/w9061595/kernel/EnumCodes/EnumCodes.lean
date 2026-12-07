import Init

/-! Public point and triangle codes for the eleven-point rank-three coloring certificate. -/
namespace E19Enum

abbrev Triple := Nat × Nat × Nat
abbrev State := List Nat

/-- Triple codes are zero based, in ascending lexicographic order of their three points. -/
def triples : List Triple := (List.range 11).flatMap fun a =>
  (List.range 11).flatMap fun b =>
    if a < b then ((List.range 11).filter fun c => b < c).map fun c => (a,b,c) else []

def decode (i : Nat) : Triple := triples[i]?.getD (0,0,0)

def tripleArray : Array Triple := triples.toArray

def fastDecode (i : Nat) : Triple := tripleArray[i]?.getD (0,0,0)

theorem fastDecode_eq (i : Nat) : fastDecode i = decode i := by
  simp [fastDecode, tripleArray, decode]

private def chooseTwo (n : Nat) : Nat := n*(n-1)/2
private def chooseThree (n : Nat) : Nat := n*(n-1)*(n-2)/6

def sortedId (a b c : Nat) : Nat :=
  165 - chooseThree (11-a) + (chooseTwo (10-a) - chooseTwo (11-b)) + (c-b-1)

def idOf (a b c : Nat) : Nat :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  sortedId lo (a+b+c-lo-hi) hi

def label (p : List Nat) (i : Nat) : Nat := p[i]?.getD 11

def imageId (p : List Nat) (i : Nat) : Nat :=
  let (a,b,c) := fastDecode i
  idOf (label p a) (label p b) (label p c)

def permutationOK (p : List Nat) : Bool :=
  p.length == 11 && (List.range 11).all p.contains

def pairId (a b : Nat) : Nat :=
  let lo := min a b
  let hi := max a b
  55 - chooseTwo (11-lo) + (hi-lo-1)

def pairMask (i : Nat) : Nat :=
  let (a,b,c) := fastDecode i
  (1 <<< pairId a b) ||| (1 <<< pairId a c) ||| (1 <<< pairId b c)

def occupied (s : State) : Nat := s.foldl (fun m t => m ||| pairMask t) 0

def allowed (s : State) (i : Nat) : Bool := i < 165 && (occupied s &&& pairMask i == 0)

def orderedImage (p : List Nat) (s : State) : State :=
  (s.map (imageId p)).mergeSort

set_option maxRecDepth 100000 in
theorem all_codes_roundtrip : (List.range 165).all (fun i =>
    let (a,b,c) := fastDecode i
    a < b && b < c && c < 11 && idOf a b c == i) = true := by decide

set_option maxRecDepth 100000 in
theorem triple_count : triples.length = 165 := by decide

end E19Enum
