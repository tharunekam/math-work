import PhysicalConicCoordinateCore

namespace Erdos132.ConicSpokes
open Erdos132.ConicGram (Family originalSite)
open Erdos132.ConicFrame (Diagram hue xrow yrow edge)
open Erdos132.RealRootCover (Coeffs add sub scale mul)

structure Pencil where
  base : Coeffs
  delta : Coeffs

structure Anchor where
  xp : Pencil
  yp : Pencil
  ra : Pencil
  c₀ : Coeffs
  c₁ : Coeffs
  c₂ : Coeffs

def spokeRadius (C : Diagram) (i : Nat) : Pencil :=
  if i=5 then ⟨[],[1]⟩ else ⟨hue C i,[]⟩

def qp (x y : Coeffs) : Coeffs := add (add (mul x x) (mul x y)) (mul y y)

def xNumerator (q a b c : Coeffs) : Coeffs := add (sub (add q a) (scale 2 b)) c

def yNumerator (q a b c : Coeffs) : Coeffs := sub (add (add q a) b) (scale 2 c)

def anchor (C : Diagram) (i j k : Nat) : Anchor :=
  let a:=spokeRadius C i
  let b:=spokeRadius C j
  let c:=spokeRadius C k
  let x:Pencil:=⟨xNumerator C.common a.base b.base c.base,
                   xNumerator [] a.delta b.delta c.delta⟩
  let y:Pencil:=⟨yNumerator C.common a.base b.base c.base,
                   yNumerator [] a.delta b.delta c.delta⟩
  let q9:=scale 9 C.common
  let cross:=add (add (mul (scale 2 x.base) x.delta) (mul x.base y.delta))
    (add (mul y.base x.delta) (mul (scale 2 y.base) y.delta))
  ⟨x,y,a,sub (qp x.base y.base) (mul q9 a.base),sub cross (mul q9 a.delta),qp x.delta y.delta⟩

/-- The target pencil has value zero for each actual spoke to pin n. -/
def line (F : Family) (C : Diagram) (A : Anchor) (n label : Nat) : Pencil :=
  let r:=spokeRadius C label
  let px:=xrow C n
  let py:=yrow C n
  let dx:=add (scale 2 px) py
  let dy:=add px (scale 2 py)
  let q9:=scale 9 C.common
  let l:=edge F C (originalSite F 0) n
  ⟨sub (mul q9 (sub (add l A.ra.base) r.base)) (add (mul A.xp.base dx) (mul A.yp.base dy)),
   sub (mul q9 (sub A.ra.delta r.delta)) (add (mul A.xp.delta dx) (mul A.yp.delta dy))⟩

def mixed (A : Anchor) (L : Pencil) : Coeffs :=
  add (sub (mul A.c₀ (mul L.delta L.delta)) (mul A.c₁ (mul L.delta L.base)))
    (mul A.c₂ (mul L.base L.base))

def pair (L R : Pencil) : Coeffs := sub (mul L.delta R.base) (mul R.delta L.base)

end Erdos132.ConicSpokes
