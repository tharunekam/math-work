import Std

namespace Erdos132.DecagonEdgeRadii

def scale : Int := 1000000000000

structure Box where
  lo : Int
  hi : Int
  deriving DecidableEq, Inhabited, Repr

def atom (n : Int) : Box := ⟨n * scale, n * scale⟩
def add (u v : Box) : Box := ⟨u.lo + v.lo, u.hi + v.hi⟩
def neg (u : Box) : Box := ⟨-u.hi, -u.lo⟩
def sub (u v : Box) : Box := add u (neg v)
def divPos (u : Box) (k : Int) : Box := ⟨u.lo / k, -((-u.hi) / k)⟩
def mul (u v : Box) : Box :=
  let a := u.lo*v.lo
  let b := u.lo*v.hi
  let c := u.hi*v.lo
  let d := u.hi*v.hi
  ⟨min (min a b) (min c d) / scale, -((-(max (max a b) (max c d))) / scale)⟩

def overlap (u v : Box) : Bool := u.lo ≤ v.hi && v.lo ≤ u.hi

def sqrtCheck (u v : Box) : Bool := decide
  (0 ≤ v.lo ∧ v.lo ≤ v.hi ∧ (v.lo = 0 ∨ v.lo*v.lo ≤ u.lo*scale) ∧
   u.hi*scale ≤ v.hi*v.hi)

def s5 : Box := ⟨2236067977499, 2236067977500⟩
def a : Box := ⟨951056516294, 951056516296⟩
def b : Box := ⟨587785252292, 587785252293⟩
def cosines : List Box := [a,b,atom 0,neg b,neg a]
def old : List Box :=
  [divPos (sub (atom 3) s5) 2, divPos (sub (atom 5) s5) 2,
   divPos (add (atom 3) s5) 2, divPos (add (atom 5) s5) 2]

def radical (j h : Nat) : Box :=
  sub (add (mul cosines[j]! cosines[j]!) old[h]!) (atom 1)

def roots : List (Option Box) := [
  some ⟨535233134657, 535233134663⟩,
  some ⟨1134228596198, 1134228596202⟩,
  some ⟨1588251392549, 1588251392551⟩,
  some ⟨1876843756399, 1876843756401⟩,
  none,
  some ⟨852911199399, 852911199402⟩,
  some ⟨1401258538443, 1401258538445⟩,
  some ⟨1721489323684, 1721489323686⟩,
  none,
  some ⟨618033988749, 618033988751⟩,
  some ⟨1272019649513, 1272019649515⟩,
  some ⟨1618033988749, 1618033988750⟩,
  none,
  some ⟨852911199399, 852911199402⟩,
  some ⟨1401258538443, 1401258538445⟩,
  some ⟨1721489323684, 1721489323686⟩,
  some ⟨535233134657, 535233134663⟩,
  some ⟨1134228596198, 1134228596202⟩,
  some ⟨1588251392549, 1588251392551⟩,
  some ⟨1876843756399, 1876843756401⟩]

def baseCheck : Bool :=
  sqrtCheck (atom 5) s5 &&
  sqrtCheck (divPos (add (atom 5) s5) 8) a &&
  sqrtCheck (divPos (sub (atom 5) s5) 8) b &&
  (List.range 20).all (fun t =>
    match roots[t]! with
    | none => (radical (t/4) (t%4)).hi < 0
    | some v => sqrtCheck (radical (t/4) (t%4)) v)

def spokes (r : Box) : List Box :=
  cosines.map (fun c => sub (add (atom 1) (mul r r)) (mul (atom 2) (mul c r)))

structure Hit where
  j : Nat
  h : Nat
  r : Box
  deriving DecidableEq, Inhabited, Repr

def rows : List Hit := (List.range 20).flatMap (fun t =>
  match roots[t]! with
  | none => []
  | some v =>
    let c := cosines[t/4]!
    ([sub c v, add c v].filter (fun r =>
       0 < r.hi && ((spokes r)[4]!).lo ≤ 4*scale)).map
         (fun r => ⟨t/4,t%4,r⟩))

def indices : List (Nat × Nat) := (List.range 5).flatMap fun j =>
  (List.range 4).map fun h => (j,h)

def uniqueOld (r : Hit) : Bool :=
  0 < r.r.lo && indices.filter (fun q =>
    overlap ((spokes r.r)[q.1]!) old[q.2]!) == [(r.j,r.h)]

def fresh (r : Hit) : List Box :=
  ((List.range 5).filter (fun j => j != r.j)).map (fun j => (spokes r.r)[j]!)

def compareRows (r s : Hit) : Bool :=
  !(overlap r.r s.r) &&
    ((fresh r).filter (fun x => (fresh s).any (overlap x))).length ≤ 1

def before (n : Nat) : List (Nat × Nat) := (List.range n).flatMap fun i =>
  (List.range i).map fun j => (i,j)

def tableCheck : Bool :=
  rows.length == 7 && rows.all uniqueOld &&
    (before rows.length).all (fun q => compareRows rows[q.1]! rows[q.2]!)

def four (i : Nat) : List Box :=
  ((List.range 5).filter (fun j => j != i)).map (fun j => cosines.reverse[j]!)

def interiorDifference (x y : List Box) (k : Nat) : Box :=
  sub (mul (sub x[k]! x[0]!) (sub y[3]! y[0]!))
      (mul (sub y[k]! y[0]!) (sub x[3]! x[0]!))

def distinctShapes : Bool := (before 5).all (fun q =>
  [1,2].any (fun k => !(overlap (interiorDifference (four q.1) (four q.2) k) (atom 0))))

theorem base_checked : baseCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seven_radii_checked : tableCheck = true := by decide +kernel
theorem affine_shapes_checked : distinctShapes = true := by decide +kernel

end Erdos132.DecagonEdgeRadii

#print axioms Erdos132.DecagonEdgeRadii.base_checked
#print axioms Erdos132.DecagonEdgeRadii.seven_radii_checked
#print axioms Erdos132.DecagonEdgeRadii.affine_shapes_checked
