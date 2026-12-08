import ConicObserverPruningInputs

namespace Erdos132.ConicGeneric
open Erdos132.ConicFrame (Diagram hue xrow yrow)
open Erdos132.RealRootCover (Coeffs add sub scale mul agree)
open Erdos132.ConicSpokes (qp)

def label (word i : Nat) : Nat := (word/6^i)%6

structure Chart where
  word : Nat
  a : Nat
  b : Nat
  c : Nat
  det : Coeffs
  x : Coeffs
  y : Coeffs

def radius (C : Diagram) (h : Nat) : Coeffs := scale 9 (mul C.common (hue C h))

def normals (C : Diagram) (u v : Nat) : Coeffs × Coeffs × Coeffs :=
  let x:=xrow C u
  let y:=yrow C u
  let z:=xrow C v
  let w:=yrow C v
  let dx:=sub z x
  let dy:=sub w y
  (add (scale 2 dx) dy,add dx (scale 2 dy),sub (qp z w) (qp x y))

def formula (C : Diagram) (T : Chart) (u v : Nat) : Coeffs × Coeffs × Coeffs :=
  let n:=normals C u v
  let a:=label T.word u
  let b:=label T.word v
  (n.1,n.2.1,if a=5 then n.2.2 else add n.2.2 (sub (radius C a) (radius C b)))

def chartOK (C : Diagram) (T : Chart) : Bool :=
  let f:=formula C T T.a T.b
  let g:=formula C T T.a T.c
  let a:=label T.word T.a
  let b:=label T.word T.b
  let c:=label T.word T.c
  decide (T.a<7 ∧ T.b<7 ∧ T.c<7 ∧
    ((a=5 ∧ b=5 ∧ c=5) ∨ (a<5 ∧ b<5 ∧ c<5))) &&
  agree T.det (sub (mul f.1 g.2.1) (mul f.2.1 g.1)) &&
  agree T.x (sub (mul f.2.2 g.2.1) (mul f.2.1 g.2.2)) &&
  agree T.y (sub (mul f.1 g.2.2) (mul g.1 f.2.2))

def measuredNumerator (C : Diagram) (T : Chart) (i : Nat) : Coeffs :=
  qp (sub T.x (mul T.det (xrow C i))) (sub T.y (mul T.det (yrow C i)))

inductive Fate where
  | onlyOld
  | candidate (pin : Nat)
  | zero (pin : Nat)
  | duplicate (pin oldHue : Nat)

structure Entry where
  chart : Chart
  fate : Fate

def fateOK (C : Diagram) (e : Entry) : Bool :=
  let T:=e.chart
  match e.fate with
  | .onlyOld => (List.range 7).all (fun n=>decide (label T.word n<5))
  | .candidate i => decide (i<7 ∧ label T.word i=5)
  | .zero i => decide (i<7 ∧ label T.word i=5) && agree (measuredNumerator C T i) []
  | .duplicate i h => decide (i<7 ∧ label T.word i=5 ∧ h<5) &&
      agree (measuredNumerator C T i) (mul (radius C h) (mul T.det T.det))

def entryOK (C : Diagram) (e : Entry) : Bool := chartOK C e.chart && fateOK C e

end Erdos132.ConicGeneric
