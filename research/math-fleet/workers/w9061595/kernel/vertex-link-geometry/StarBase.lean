import EnumCodes

namespace E19Star

open E19Enum

def edgeTable : List (Nat × Nat) :=
  (List.range 10).flatMap fun x =>
    ((List.range 10).filter (fun y => x < y)).map (fun y => (x, y))

def edge (i : Nat) : Nat × Nat := edgeTable[i]?.getD (0, 0)

def pairsOf (q : Nat) : List Nat :=
  (List.range 45).filter (fun i => q.testBit i)

def extend (n : Nat) (B : State) (q : Nat) : State :=
  B ++ (pairsOf q).map (fun i =>
    let (x, y) := edge i
    sortedId x y n)

def atMostOne (w : Nat) : Bool := w &&& (w - 1) == 0

def covers (safe spare q : Nat) : Bool :=
  (q &&& (safe ||| spare) == q) && atMostOne (q &&& spare)

def oldDegree (B : State) (x : Nat) : Nat :=
  (B.filter fun t =>
    let (a,b,c) := fastDecode t
    x == a || x == b || x == c).length

def matchedAt (q x : Nat) : Bool :=
  (pairsOf q).any fun i => (edge i).1 == x || (edge i).2 == x

def fitsEdge (n : Nat) (B : State) (i : Nat) : Bool :=
  let (x,y) := edge i
  y < n && !(occupied B).testBit (pairId x y)

def admissible (n : Nat) (B : State) (q : Nat) : Bool :=
  let k := (pairsOf q).length
  (pairsOf q).all (fitsEdge n B) &&
    (List.range n).all (fun x =>
      decide (k ≤ oldDegree B x + (if matchedAt q x then 1 else 0)))

end E19Star
