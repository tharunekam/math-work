import Init

namespace Erdos132.PhysicalMinorCertificate

abbrev Graph := Array Nat
abbrev Catalogue := Array (Array Graph)

def adjacent (g : Graph) (i j : Nat) : Bool := g[i]!.testBit j
def indices (n : Nat) := List.range n
def selected (mask n : Nat) := (indices n).filter mask.testBit
def pairTest (v : List Nat) (p : Nat → Nat → Bool) : Bool :=
  v.all (fun i => v.all (fun j => (i == j) || p i j))
def crossTest (v w : List Nat) (p : Nat → Nat → Bool) : Bool :=
  v.all (fun i => w.all (fun j => p i j))

/-- The Leibniz determinant evaluated by a shared cofactor expansion of the last rows. -/
def det5 (entry : Nat → Nat → Int) : Int :=
  let d0 := entry 4 0
  let d1 := entry 4 1
  let d2 := entry 4 2
  let d3 := entry 4 3
  let d4 := entry 4 4
  let d01 := entry 3 0 * d1 - entry 3 1 * d0
  let d02 := entry 3 0 * d2 - entry 3 2 * d0
  let d03 := entry 3 0 * d3 - entry 3 3 * d0
  let d04 := entry 3 0 * d4 - entry 3 4 * d0
  let d12 := entry 3 1 * d2 - entry 3 2 * d1
  let d13 := entry 3 1 * d3 - entry 3 3 * d1
  let d14 := entry 3 1 * d4 - entry 3 4 * d1
  let d23 := entry 3 2 * d3 - entry 3 3 * d2
  let d24 := entry 3 2 * d4 - entry 3 4 * d2
  let d34 := entry 3 3 * d4 - entry 3 4 * d3
  let d012 := entry 2 0 * d12 - entry 2 1 * d02 + entry 2 2 * d01
  let d013 := entry 2 0 * d13 - entry 2 1 * d03 + entry 2 3 * d01
  let d014 := entry 2 0 * d14 - entry 2 1 * d04 + entry 2 4 * d01
  let d023 := entry 2 0 * d23 - entry 2 2 * d03 + entry 2 3 * d02
  let d024 := entry 2 0 * d24 - entry 2 2 * d04 + entry 2 4 * d02
  let d034 := entry 2 0 * d34 - entry 2 3 * d04 + entry 2 4 * d03
  let d123 := entry 2 1 * d23 - entry 2 2 * d13 + entry 2 3 * d12
  let d124 := entry 2 1 * d24 - entry 2 2 * d14 + entry 2 4 * d12
  let d134 := entry 2 1 * d34 - entry 2 3 * d14 + entry 2 4 * d13
  let d234 := entry 2 2 * d34 - entry 2 3 * d24 + entry 2 4 * d23
  let d0123 := entry 1 0 * d123 - entry 1 1 * d023 + entry 1 2 * d013 - entry 1 3 * d012
  let d0124 := entry 1 0 * d124 - entry 1 1 * d024 + entry 1 2 * d014 - entry 1 4 * d012
  let d0134 := entry 1 0 * d134 - entry 1 1 * d034 + entry 1 3 * d014 - entry 1 4 * d013
  let d0234 := entry 1 0 * d234 - entry 1 2 * d034 + entry 1 3 * d024 - entry 1 4 * d023
  let d1234 := entry 1 1 * d234 - entry 1 2 * d134 + entry 1 3 * d124 - entry 1 4 * d123
  let d01234 := entry 0 0 * d1234 - entry 0 1 * d0234 + entry 0 2 * d0134 - entry 0 3 * d0124 + entry 0 4 * d0123
  d01234


def gramInteger (g : Graph) (i j : Nat) : Int :=
  (if adjacent g i 0 then 1 else 0)+(if adjacent g j 0 then 1 else 0)-
    (if adjacent g i j then 1 else 0)

def minor (g : Graph) (rows cols : List Nat) : Bool :=
  if rows.length == 5 && cols.length == 5 then
    let mat := rows.toArray.map (fun i => cols.toArray.map (gramInteger g i))
    !(det5 (fun i j => mat[i]![j]!) % 3 == 0)
  else false

def digits (v n base : Nat) : List Nat :=
  match n with
  | 0 => []
  | n+1 => (v%base)::digits (v/base) n base

def permutation (n value : Nat) : List Nat :=
  let ds := (indices n).foldl (fun (w : Nat × List Nat) i =>
    (w.1/(i+1),w.1%(i+1)::w.2)) (value,[])
  let result := ds.2.foldl (fun (w : List Nat × List Nat) j =>
    let x := w.1[j]!
    (w.1.erase x,x::w.2)) (indices n,[])
  result.2.reverse

/-- The six correct possibilities are a nonzero minor, four-clique, two
centres with three frozen mutual neighbours, a frozen-anchor triangle, failed
rectangle, or an explicit relabelling into the next catalogue. -/
def check (catalogue : Catalogue) (g : Graph) (packed : Nat) : Bool := Id.run do
  let n := g.size
  let tag := packed%8
  let pay := packed/8
  let left := selected (pay%1024) n
  let right := selected (pay/1024) n
  let edge := adjacent g
  let missing := fun i j => !(edge i j)
  match tag with
  | 0 => return minor g left right
  | 1 => return left.length == 4 && pairTest left edge
  | 2 => return left.length == 2 && right.length == 3 &&
      crossTest left right (fun x y => x != y) && pairTest right missing && crossTest left right edge
  | 3 => return left.length == 2 && right.length == 3 &&
      crossTest left right (fun x y => x != y) && pairTest left missing &&
      pairTest right edge && crossTest left right missing
  | 4 =>
    let list := digits pay 6 10
    let i := list[0]!
    let j := list[1]!
    let a := list[2]!
    let b := list[3]!
    let c := list[4]!
    let d := list[5]!
    let scope := [a,b,c,d]
    return list.all (fun x => decide (x<n)) && i != j && !(edge i j) &&
      crossTest [i,j] scope (fun x y => x != y) && crossTest [i,j] scope missing &&
      edge a b && edge c d && !(edge a c && edge b d) && !(edge a d && edge b c)
  | 5 =>
    if pay%64 ≥ catalogue[n]!.size then return false
    let dest := catalogue[n]![pay%64]!
    let pr := permutation n (pay/64)
    return dest.size == n && pr.length == n && pr.eraseDups.length == n &&
      pr.all (fun i => decide (i<n)) &&
      crossTest (indices n) (indices n) (fun i j => edge pr[i]! pr[j]! == adjacent dest i j)
  | _ => return false

def extend (g : Graph) (k : Nat) : Graph :=
  ((indices g.size).toArray.map (fun j => g[j]! + (if k.testBit j then 2^g.size else 0))).push k

def seed (matching : Bool) (k : Nat) : Graph := Id.run do
  let n := if matching then 6 else 5
  let forced : List (Nat × Nat) := if matching then [(0,1),(2,3),(4,5)] else [(0,1),(1,2),(3,4)]
  let pairs := (indices n).flatMap (fun j => (indices j).map (fun i => (i,j)))
  let mut r := Array.replicate n 0
  let mut next := 0
  for (i,j) in pairs do
    let must := forced.contains (i,j)
    if must || k.testBit next then
      r := r.set! i (r[i]! + 2^j)
      r := r.set! j (r[j]! + 2^i)
    if !must then next := next+1
  return r

def segment (cat : Catalogue) (graphAt : Nat → Graph) (start : Nat) (words : Array Nat) : Bool :=
  (indices words.size).all fun j => check cat (graphAt (start+j)) words[j]!

def leaf (g : Graph) (v : Nat) : Bool :=
  let s := digits v 4 10
  s.eraseDups.length == 4 && s.all (fun i => decide (i<g.size)) &&
    (s.drop 1).all (fun i => g[i]! == 2^s[0]!)

end Erdos132.PhysicalMinorCertificate
