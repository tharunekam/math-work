module
prelude
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Notation
public import Init.Tactics

@[expose] public section

namespace Erdos132.ConicSignReplay

structure Quad where
  a : Int
  b : Int
  c : Int

def plus (p q : Quad) : Quad := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
def times (n : Int) (p : Quad) : Quad := ⟨n*p.a,n*p.b,n*p.c⟩
def minus (p q : Quad) := plus p (times (-1) q)

structure Family where
  denominator : Quad
  axes : List (Quad × Quad)

structure Cell where
  model : Nat
  factor : Nat
  ordinal : Nat
  D : Int
  lo : Int
  hi : Int
  pins : List (Int × Int)

def lower (b : Cell) (p : Quad) : Int :=
  let w:=b.hi-b.lo
  p.a*b.D^2+p.b*b.D*b.lo+p.c*b.lo^2+
    min 0 ((p.b*b.D+2*p.c*b.lo)*w)+min 0 (p.c*w^2)

def stride : Int := 10000000000
def sqrtLower : Int := 200557781673581021134778817087246769345421003578662689422014334114540588213986

def pin (q : Quad) (r : Cell) (xy : Quad × Quad) (center : Int × Int) : Bool :=
  let X:=times stride (plus (times 2 xy.1) xy.2)
  let lowerY:=times (6*r.D*(center.2-3)) q
  let upperY:=times (6*r.D*(center.2+3)) q
  let y0:=times (stride*sqrtLower) xy.2
  let y1:=times (stride*(sqrtLower+1)) xy.2
  [minus X (times (6*(center.1-3)) q),minus (times (6*(center.1+3)) q) X,
   minus y0 lowerY,minus upperY y0,minus y1 lowerY,minus upperY y1].all (fun p=>decide (0<lower r p))

def measures (f : Family) (r : Cell) : Bool :=
  decide (0<r.D ∧ r.lo<r.hi ∧ f.axes.length=7 ∧ r.pins.length=7 ∧
    sqrtLower^2≤3*r.D^2 ∧ 3*r.D^2≤(sqrtLower+1)^2 ∧ 0<lower r f.denominator) &&
    (f.axes.zip r.pins).all (fun e=>pin f.denominator r e.1 e.2)

end Erdos132.ConicSignReplay
