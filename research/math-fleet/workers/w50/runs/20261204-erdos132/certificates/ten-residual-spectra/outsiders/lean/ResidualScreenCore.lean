import TenCarrierCore

namespace Erdos132.ResidualScreen

open Erdos132.TenResidualExtensions (Carrier)

structure Geometry where
  p : Nat
  values : Array Nat
  old : List Nat
  flatTriangles : List (Nat × Nat × Nat)
deriving Repr

structure Frame where
  i : Nat
  j : Nat
  h : Nat
  a : Nat
  b : Nat
  c : Nat
  u : Nat
  area : Nat
deriving Repr

abbrev Triple := Nat × Nat × Nat
def plus (p a b : Nat) := (a+b)%p
def times (p a b : Nat) := (a*b)%p
def minus (p a b : Nat) := (a%p+p-b%p)%p

def Geometry.val (g : Geometry) (x : Nat) := g.values.getD x 0
def Geometry.d (g : Geometry) (c : Carrier) (i j : Nat) := g.val (c.hue i j)

def frame (g : Geometry) (c : Carrier) (t : Triple) : Frame :=
  let a:=g.d c t.1 t.2.1
  let b:=g.d c t.1 t.2.2
  let e:=g.d c t.2.1 t.2.2
  let u:=minus g.p (a+b) e
  ⟨t.1,t.2.1,t.2.2,a,b,e,u,minus g.p (4*a*b) (u*u)⟩

def oldTriples (v : List Nat) : List (Option Triple) :=
  none :: (v.flatMap (fun r => v.flatMap (fun s => v.map (fun t => some (r,s,t)))))

def samePins (c : Carrier) (F : Frame) (input : Option Triple) (site : Nat) : Bool :=
  let x:=c.hue site F.i
  let y:=c.hue site F.j
  let z:=c.hue site F.h
  match input with
  | none => (x==y) && (x==z)
  | some v => (x==v.1) && (y==v.2.1) && (z==v.2.2)

structure Computed where
  e : Nat
  x : Nat
  y : Nat
deriving Repr

def compute (g : Geometry) (F : Frame) (input : Option Triple) : Computed :=
  let p:=g.p
  let u:=match input with | none=>0 | some v=>minus p (g.val v.1) (g.val v.2.1)
  let v:=match input with | none=>0 | some v=>minus p (g.val v.1) (g.val v.2.2)
  let s:=plus p F.a u
  let t:=plus p F.b v
  ⟨minus p (F.b*s*s+F.a*t*t) (F.u*s*t),
    minus p (2*F.b*s) (F.u*t),minus p (2*F.a*t) (F.u*s)⟩

def spoke (g : Geometry) (c : Carrier) (F : Frame) (w : Computed) (i : Nat) : Nat :=
  let q:=g.d c F.i i
  let r:=g.d c F.j i
  let s:=g.d c F.h i
  minus g.p (w.e+F.area*q)
    (w.x*minus g.p (F.a+q) r+w.y*minus g.p (F.b+q) s)

def violatesPin (g : Geometry) (F : Frame) (c : Computed) : Option Triple → Bool
  | none => false
  | some row => c.e != times g.p F.area (g.val row.1)

def wide (g : Geometry) (c : Carrier) (F : Frame) (w : Computed) : Bool :=
  let vs:=g.old.map (fun x=>times g.p F.area (g.val x)) ++
    (List.range 10).map (spoke g c F w)
  decide (7<vs.eraseDups.length)

def passes (g : Geometry) (c : Carrier) (F : Frame) (v : Option Triple) : Bool :=
  let w:=compute g F v
  violatesPin g F w v || (List.range c.sites).any (samePins c F v) || wide g c F w

def screenedTriangle (g : Geometry) (c : Carrier) (i j h : Nat) : Bool :=
  let f:=frame g c (i,j,h)
  if f.area==0 then g.flatTriangles.contains (i,j,h)
  else (oldTriples g.old).all (passes g c f)

def shard (g : Geometry) (c : Carrier) (i : Nat) : Bool :=
  (List.range 10).all fun j=> (List.range 10).all fun h =>
    if i<j ∧ j<h then screenedTriangle g c i j h else true

/-- Each admitted measured triple agrees with a literal carrier row. The other two
possibilities are the single Gram obstruction and the eight-residue width obstruction. -/
theorem alternatives {g : Geometry} {c : Carrier} {i j h : Nat}
    (ok : shard g c i=true) (ij : i<j) (jh : j<h) (lt : h<10)
    (area : (frame g c (i,j,h)).area≠0)
    {v : Option Triple} (mem : v∈oldTriples g.old) :
    let f:=frame g c (i,j,h)
    let w:=compute g f v
    violatesPin g f w v=true ∨ (∃ z<c.sites, samePins c f v z=true) ∨ wide g c f w=true := by
  have hj:=List.all_eq_true.mp ok j (List.mem_range.mpr (by omega))
  have hh:=List.all_eq_true.mp hj h (List.mem_range.mpr lt)
  have hc : screenedTriangle g c i j h=true := by simpa only [if_pos ⟨ij,jh⟩] using hh
  have ht : (oldTriples g.old).all (passes g c (frame g c (i,j,h)))=true := by
    simpa [screenedTriangle,area] using hc
  have hv:=List.all_eq_true.mp ht v mem
  simp only [passes,Bool.or_eq_true,List.any_eq_true,List.mem_range] at hv
  first | exact hv | exact or_assoc.mp hv

end Erdos132.ResidualScreen
#print axioms Erdos132.ResidualScreen.alternatives
