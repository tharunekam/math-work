import FiniteGridRecords

namespace MO121687.FiniteGrid.Packed

/-- Wide radix packed integer costs for all degrees at once. -/
structure Param where
  bits : ℕ
  base : ℕ
  limit : ℕ
  guard : ℕ
  pad : ℕ

def param (g : ℕ) : Param :=
  let k := 24*g+32
  let B := 2^k
  let geom := (B^(3*g+1)-1)/(B-1)
  ⟨k,B,B^(3*g+1),geom*(B/2),geom*(B/8)⟩

def clean (p : Param) (x : ℕ) : Bool :=
  x<p.limit && (x &&& p.guard == 0)

def ge (p : Param) (x y : ℕ) : Bool :=
  clean p x && clean p y && ((p.guard+x-y) &&& p.guard == p.guard)

def minimum (p : Param) (x y : ℕ) : ℕ :=
  let sel := (p.guard+x-y) &&& p.guard
  let m := sel - (sel >>> (p.bits-1))
  x ^^^ ((x ^^^ y) &&& m)

def wt (r : Record) (i j : ℕ) :=
  if r.pointwise then 1 else r.us[i]?.getD 0 * r.vs[j]?.getD 0

def atomBound (p : Param) (r : Record) (i j : ℕ) : Bool :=
  wt r i j*r.g^2*(r.g+1)^(3*r.g) < p.base/2

def atom (p : Param) (r : Record) (i j : ℕ) : ℕ × ℕ :=
  let g := r.g
  let u := r.a+i
  let v := r.c+j
  let L := 2*u+v
  let A := 1+(g-1)*p.base
  let B := 1+g*p.base
  let w := wt r i j
  (w*g^2*A^L, w*((g-u)*(g-v)*B^L+u*(g-v)*B^(L-2)+(g-u)*v*B^(L-1)+u*v*B^(L-3)))

/-- Columns are held in descending order, preceded by the empty suffix. -/
def sweep (p : Param) (r : Record) (i : ℕ) : Nat → List ℕ → ℕ → ℕ → ℕ → Bool × List ℕ
  | 0,_,_,_,_ => (true,[])
  | k+1,[],_,_,_ => (false,[])
  | k+1,q::qs,s,t,best =>
    let cell := atom p r i k
    let sx := s+cell.1
    let sy := t+cell.2
    let next := minimum p best (q+sx-sy)
    let rest := sweep p r i k qs sx sy next
    (atomBound p r i k && clean p q && clean p sx && clean p sy &&
      ge p best next && ge p (q+sx) (next+sy) && rest.1, next::rest.2)

def walk (p : Param) (r : Record) : ℕ → ℕ → List ℕ → Bool
  | 0,_,prev => ge p (prev.getLastD 0) p.pad
  | k+1,i,_::qs =>
    let row := sweep p r i r.w qs 0 0 p.pad
    row.1 && walk p r k (i+1) (p.pad::row.2)
  | _+1,_,[] => false

def pointCells (p : Param) (r : Record) : Bool :=
  (List.range r.h).all fun i => (List.range r.w).all fun j =>
    let c:=atom p r i j
    atomBound p r i j && ge p c.1 c.2

def packedCheck (r : Record) :=
  let p := param r.g
  if r.pointwise then pointCells p r else
    walk p r r.h 0 (List.replicate (r.w+1) p.pad)

end MO121687.FiniteGrid.Packed
