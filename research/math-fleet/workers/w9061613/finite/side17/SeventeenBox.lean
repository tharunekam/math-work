import Init
namespace PentominoSeventeen.Box
def area (a b : Nat) := (a+2)*(b+2)
def square (b x y : Nat) := 2^((b+2)*x+y)
def tile (b x y i j : Nat) :=
  (List.range 3).foldl (fun m k => m ||| square b (x+2*i) (y+k) ||| square b (x+k) (y+2*j)) 0
def core (a b : Nat) :=
  (List.range a).foldl (fun m x => m ||| ((2^b-1) <<< ((b+2)*x))) 0
def rawTiles (a b : Nat) :=
  (List.range a).flatMap fun x => (List.range b).flatMap fun y =>
    (List.range 2).flatMap fun i => (List.range 2).map fun j => tile b x y i j
def optional (a b : Nat) := (rawTiles a b).filter fun m => (m &&& core a b)==0
def tagged (a b k m : Nat) :=
  let extra := optional a b
  if m∈extra then m ||| 2^(area a b+k+extra.idxOf m) else m
def moves (a b k : Nat) :=
  (rawTiles a b).map (tagged a b k) ++
  (List.range (a+1)).flatMap (fun x => (List.range (b+1)).flatMap (fun y =>
    (List.range k).map fun j => square b x y ||| 2^(area a b+j))) ++
  (List.range (optional a b).length).map (fun j => 2^(area a b+k+j))
def size (a b k : Nat) := area a b+k+(optional a b).length
def required (a b k : Nat) := core a b ||| ((2^(k+(optional a b).length)-1) <<< area a b)
def gather (f : Nat→Bool) : Nat → Nat
  | 0 => 0
  | n+1 => gather f n ||| (if f n then 2^n else 0)
def horizontal (a b m : Nat) := gather (fun p=>m.testBit ((b+2)*(p%a)+b+p/a)) (2*a)
def vertical (a b m : Nat) := gather (fun p=>m.testBit ((b+2)*(a+p/b)+p%b)) (2*b)
def mate (w q : Nat) :=
  let base := 2^w
  let complement := base*base-1-q
  complement%base*base+complement/base
end PentominoSeventeen.Box
