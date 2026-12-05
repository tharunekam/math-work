prelude
import Init.Notation
import C00PrimitiveGuard

namespace VegaRayPolicies
noncomputable section

structure Frac where
  num : Nat
  den : Nat
structure Interval where
  lo : Frac
  hi : Frac

def ratLe (x y : Frac) := Nat.ble (x.num*y.den) (y.num*x.den)
def zero : Frac := ⟨0,1⟩
def one : Frac := ⟨1,1⟩
def cut : Frac := ⟨13,18⟩
def unit : Interval := ⟨zero,one⟩

/-- Domain of the affine inequality obtained by comparing its two endpoint pairs. -/
def halfspace (a b c d : Nat) : Option Interval :=
  match Nat.ble b a, Nat.ble d c with
  | true,true => some unit
  | false,false => none
  | true,false => some ⟨zero,⟨a-b,(a-b)+(d-c)⟩⟩
  | false,true => some ⟨⟨b-a,(b-a)+(c-d)⟩,one⟩

def meet (x y : Option Interval) : Option Interval :=
  match x, y with
  | some i, some j =>
    let lo := match ratLe i.lo j.lo with | true => j.lo | false => i.lo
    let hi := match ratLe i.hi j.hi with | true => i.hi | false => j.hi
    match ratLe lo hi with | true => some ⟨lo,hi⟩ | false => none
  | _, _ => none

structure Counts where
  inside : Nat
  outside : Nat
  ii : Nat
  io : Nat
  oo : Nat
  pivotI : Nat
  pivotO : Nat

def feasible (s : Counts) (pivot : Nat) : Option Interval :=
  let mass0 := 26*s.inside
  let mass1 := 10*(s.inside+s.outside)
  let cap0 := 26*VegaC00Primitive.capacity0 pivot
  meet (halfspace 65 mass0 65 mass1)
    (halfspace (mass0+cap0) 65 (mass1+10) 65)

structure Allocation where
  inside : Nat
  outside : Nat
  pivot : Nat

def allocation (s : Counts) (t : Frac) : Allocation :=
  let x := 26*t.den-16*t.num
  let y := 10*t.num
  ⟨x,y,65*t.den-(s.inside*x+s.outside*y)⟩

/-- Sum of the two orientations of the endpoint's mixed edge products. -/
def ordered (s : Counts) (l r : Allocation) : Nat :=
  2*s.ii*l.inside*r.inside + s.io*(l.inside*r.outside+l.outside*r.inside)
    + 2*s.oo*l.outside*r.outside
    + s.pivotI*(l.pivot*r.inside+l.inside*r.pivot)
    + s.pivotO*(l.pivot*r.outside+l.outside*r.pivot)

def above (s : Counts) (low : Bool) (l r : Frac) : Bool :=
  let value := ordered s (allocation s l) (allocation s r)
  let m := l.num*r.den + r.num*l.den
  match low with
  | true => Nat.ble (676*l.den*r.den+656*l.num*r.num) (value+416*m)
  | false => Nat.ble (260*m+80*l.num*r.num) value

def onPiece (s : Counts) (low : Bool) (i : Option Interval) : Bool :=
  match i with
  | none => true
  | some x =>
    VegaC00Primitive.both (above s low x.lo x.lo)
      (VegaC00Primitive.both (above s low x.lo x.hi) (above s low x.hi x.hi))

def leaf (s : Counts) (pivot : Nat) : Bool :=
  let i := feasible s pivot
  VegaC00Primitive.both (onPiece s true (meet i (some ⟨zero,cut⟩)))
    (onPiece s false (meet i (some ⟨cut,one⟩)))

def empty : Counts := ⟨0,0,0,0,0,0,0⟩

/-- Existing full vertices greater than i that are adjacent to i and lie in class k. -/
def selectedNeighbors (i mask k : Nat) : Nat :=
  VegaC00Primitive.tabulateSum 13 (fun j =>
    VegaC00Primitive.choose
      (VegaC00Primitive.both (VegaC00Primitive.bit mask j)
        (VegaC00Primitive.both (VegaC00Primitive.edge i j)
          (Nat.beq (VegaC00Primitive.capacity0 j) k))) 1)

def insert (s : Counts) (pivot i mask : Nat) : Counts :=
  let a := selectedNeighbors i mask 1
  let b := selectedNeighbors i mask 0
  let p := VegaC00Primitive.choose (VegaC00Primitive.edge i pivot) 1
  match VegaC00Primitive.capacity0 i with
  | 0 => ⟨s.inside,s.outside+1,s.ii,s.io+a,s.oo+b,s.pivotI,s.pivotO+p⟩
  | _ => ⟨s.inside+1,s.outside,s.ii+a,s.io+b,s.oo,s.pivotI+p,s.pivotO⟩

/-- Descending binary recursion includes and excludes every vertex except the pivot. -/
def walk (pivot : Nat) (n : Nat) : Nat → Counts → Bool :=
  Nat.rec (fun _ s => leaf s pivot) (fun i previous mask s =>
    let absent := previous mask s
    match Nat.beq i pivot with
    | true => absent
    | false => VegaC00Primitive.both absent
        (previous (mask+Nat.pow 2 i) (insert s pivot i mask))) n

def verify (pivot : Nat) : Bool := walk pivot 13 0 empty

end
end VegaRayPolicies
