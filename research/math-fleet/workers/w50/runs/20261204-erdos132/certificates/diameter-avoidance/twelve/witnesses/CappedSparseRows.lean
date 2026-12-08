module
prelude
public import FourCoefficient
public import Init
@[expose] public section

namespace Erdos132.CappedSparseRows

open Erdos132.FourCoefficient

inductive Shape where | hex | hept
deriving DecidableEq, Repr

def modulus : Shape → Modulus
  | .hex => .linear 0
  | .hept => .cubic (-1) 6 (-5)

def old : Shape → Nat → V
  | .hex, 0 => constant 1
  | .hex, 1 => constant 4
  | .hex, _ => constant 3
  | .hept, 0 => constant 1
  | .hept, 1 => ⟨0,1,0,0⟩
  | .hept, _ => ⟨1,-2,1,0⟩

def word : Shape → Nat
  | .hex => 0x2201490002440000
  | .hept => 0x101021148a04a440

def perm : Shape → Nat → Nat
  | .hex,2 => 3
  | .hex,3 => 2
  | _,i => i

def edge (c : Shape) (i j : Nat) : V :=
  let a := min (perm c i) (perm c j)
  let b := max (perm c i) (perm c j)
  if a=b then constant 0 else old c ((word c / 8^(a*(13-a)/2+(b-a-1)))%8)

structure Linear where
  c : V
  x : V
  y : V
deriving Repr

structure Quadratic where
  c : V
  x : V
  y : V
  xx : V
  xy : V
  yy : V
deriving BEq, DecidableEq, Repr

def con (v : V) : Linear := ⟨v,constant 0,constant 0⟩
def linX : Linear := ⟨constant 0,constant 1,constant 0⟩
def linY : Linear := ⟨constant 0,constant 0,constant 1⟩

def star (c : Shape) (w i : Nat) : Linear :=
  let (radix,offset) := match c with | .hex=>(4,1) | .hept=>(5,0)
  match w/radix^i%radix+offset with
  | 3 => linX
  | 4 => linY
  | k => con (old c k)

def lmap (f : V → V) (a : Linear) : Linear := ⟨f a.c,f a.x,f a.y⟩
def lzip (f : V → V → V) (a b : Linear) : Linear := ⟨f a.c b.c,f a.x b.x,f a.y b.y⟩
def qmap (f : V → V) (a : Quadratic) : Quadratic := ⟨f a.c,f a.x,f a.y,f a.xx,f a.xy,f a.yy⟩
def qzip (f : V → V → V) (a b : Quadratic) : Quadratic :=
  ⟨f a.c b.c,f a.x b.x,f a.y b.y,f a.xx b.xx,f a.xy b.xy,f a.yy b.yy⟩
def prod (m : Modulus) (a b : Linear) : Quadratic :=
  let f := mul m
  ⟨f a.c b.c, add (f a.x b.c) (f a.c b.x), add (f a.c b.y) (f a.y b.c),
    f a.x b.x, add (f a.x b.y) (f a.y b.x), f a.y b.y⟩

structure Frame where
  a : V
  c : V
  t : V
  g : V
  u : Linear
  v : Linear

def frame (c : Shape) (w : Nat) : Frame :=
  let a := edge c 0 1
  let b := edge c 0 2
  let t := sub (add a b) (edge c 1 2)
  let g := sub (scale 4 (mul (modulus c) a b)) (mul (modulus c) t t)
  ⟨a,b,t,g,lzip add (con a) (lzip sub (star c w 0) (star c w 1)),
    lzip add (con b) (lzip sub (star c w 0) (star c w 2))⟩

def line (c : Shape) (w i : Nat) (f : Frame) : Linear :=
  let m := mul (modulus c)
  let d := edge c 0 i
  let W := sub (add f.a d) (edge c 1 i)
  let Z := sub (add f.c d) (edge c 2 i)
  let k := sub (scale 2 (m f.c W)) (m f.t Z)
  let k' := sub (scale 2 (m f.a Z)) (m f.t W)
  lzip add (lmap (m f.g) (lzip sub (lzip sub (star c w i) (star c w 0)) (con d)))
    (lzip add (lmap (m k) f.u) (lmap (m k') f.v))

def norm (c : Shape) (w : Nat) (f : Frame) : Quadratic :=
  let m := mul (modulus c)
  let p := prod (modulus c)
  qzip sub
    (qzip add (qzip sub (qmap (m f.c) (p f.u f.u)) (qmap (m f.t) (p f.u f.v)))
      (qmap (m f.a) (p f.v f.v)))
    (qmap (m f.g) (p (star c w 0) (con (constant 1))))

def row (c : Shape) (w i : Nat) (f : Frame) : Quadratic :=
  if i<12 then
    let l := line c w (3+i/3) f
    let b := match i%3 with | 0=>con (constant 1) | 1=>linX | _=>linY
    prod (modulus c) l b
  else norm c w f

def target (c : Shape) (index : Nat) : Quadratic :=
  let one := con (constant 1)
  let p := prod (modulus c)
  match index with
  | 0 => p one one
  | 1 => p linX one
  | 2 => p linY one
  | _ => p (lzip sub linX one) (lzip sub linY one)

structure Certificate where
  chart : Shape
  observer : Nat
  goal : Nat
  denominator : V
  weights : List (Nat × V)
deriving Repr

def zero : Quadratic := ⟨constant 0,constant 0,constant 0,constant 0,constant 0,constant 0⟩

def degreeOK (c : Shape) (d : V) : Bool :=
  match c with
  | .hex => decide (d.b = 0 ∧ d.c = 0 ∧ d.d = 0)
  | .hept => decide (d.d = 0)

theorem degreeOK_iff (c : Shape) (d : V) : degreeOK c d = true ↔ Closed (modulus c) d := by
  cases c <;> simp [degreeOK,Closed,modulus]

def verify (cert : Certificate) : Bool :=
  let c := cert.chart
  let f := frame c cert.observer
  let m := mul (modulus c)
  let rhs := cert.weights.foldl (fun v (i,a) => qzip add v (qmap (m a) (row c cert.observer i f))) zero
  decide (cert.goal < 4) && degreeOK c cert.denominator && decide (cert.denominator ≠ constant 0) &&
    cert.weights.all (fun p=>p.1 < 13) &&
    decide (qmap (m cert.denominator) (target c cert.goal) = rhs)

end Erdos132.CappedSparseRows
