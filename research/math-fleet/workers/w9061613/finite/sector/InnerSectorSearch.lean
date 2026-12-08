import SeventeenSearch
namespace PentominoSeventeen.Inner

open Box

def valid (i x y : Nat) : Bool := decide (2≤i ∨ (x<9 ∧ y<9))

def moves (a b k : Nat) :=
  (rawTiles a b).map (tagged a b k) ++
  (List.range (a+1)).flatMap (fun x => (List.range (b+1)).flatMap (fun y =>
    ((List.range k).filter (fun j=>valid j x y)).map fun j => square b x y ||| 2^(area a b+j))) ++
  (List.range (optional a b).length).map (fun j=>2^(area a b+k+j))

def table (a b k : Nat) :=
  (Array.range (size a b k)).map fun p =>
    if (required a b k).testBit p then (moves a b k).filter (fun q=>q.testBit p) else []

def ways (a b k p : Nat) := ((table a b k)[p]?).getD []

def verify (a b k fuel : Nat) (judge : Nat → Nat → Bool) :=
  Automatic.run (required a b k) (Automatic.points a b k) (ways a b k)
    (fun full=>judge (horizontal a b full) (vertical a b full)) fuel 0

theorem ways_member {a b k p q : Nat} (bound : p<size a b k)
    (need : (required a b k).testBit p=true) (member : q∈moves a b k) (hit : q.testBit p=true) :
    q∈ways a b k p := by
  simp [ways,table,bound,need,member,hit]

end PentominoSeventeen.Inner
