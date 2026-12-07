import ResidualScreenCore

namespace Erdos132.ResidualCarrierIdentities

open Erdos132.ResidualScreen (Triple Geometry)
open Erdos132.TenResidualExtensions (Carrier)
abbrev Vec := List Int

def add : Vec → Vec → Vec
  | [],r => r
  | l,[] => l
  | a::l,b::r => (a+b)::add l r

def scale (a : Int) (x : Vec) : Vec := x.map (a*·)
def sub (x y : Vec) : Vec := add x (scale (-1) y)

def mul : Vec → Vec → Vec
  | [],_ => []
  | a::l,r => add (scale a r) (0 :: mul l r)

def dividesWith (f x witness : Vec) : Bool :=
  (sub x (mul f witness)).all (fun a=>a==0)

structure ExactModel where
  equations : Array Vec
  relation : Vec
  flatWitness : List (Triple × Vec)
  extra : Array (Triple × Array Vec)
deriving Repr

def value (m : ExactModel) (c : Carrier) (i j : Nat) : Vec :=
  m.equations.getD (c.hue i j) []

structure Frame where
  a : Vec
  b : Vec
  c : Vec
  u : Vec
  area : Vec
deriving Repr

def frame (m : ExactModel) (c : Carrier) (s : Triple) : Frame :=
  let a:=value m c s.1 s.2.1
  let b:=value m c s.1 s.2.2
  let e:=value m c s.2.1 s.2.2
  let u:=sub (add a b) e
  ⟨a,b,e,u,sub (scale 4 (mul a b)) (mul u u)⟩

structure Weights where
  denom : Vec
  fst : Vec
  snd : Vec
  third : Vec
  spread : Vec
deriving Repr

def weights (m : ExactModel) (c : Carrier) (s : Triple) (e : Nat) : Weights :=
  let f:=frame m c s
  let a0:=value m c e s.1
  let t:=add f.a (sub a0 (value m c e s.2.1))
  let r:=add f.b (sub a0 (value m c e s.2.2))
  let x:=sub (scale 2 (mul f.b t)) (mul f.u r)
  let y:=sub (scale 2 (mul f.a r)) (mul f.u t)
  let z:=sub (sub f.area x) y
  let variance:=add (add (mul (mul z x) f.a) (mul (mul z y) f.b)) (mul (mul x y) f.c)
  ⟨f.area,x,y,z,variance⟩

def residual (m : ExactModel) (c : Carrier) (s : Triple) (e w : Nat) : Vec :=
  let v:=weights m c s e
  let sum:=add (add (mul v.third (value m c w s.1)) (mul v.fst (value m c w s.2.1)))
    (mul v.snd (value m c w s.2.2))
  add (sub (mul (mul v.denom v.denom) (value m c e w)) (mul v.denom sum)) v.spread

def testFlat (m : ExactModel) (c : Carrier) : Bool :=
  m.flatWitness.all fun (s,q)=>dividesWith m.relation (frame m c s).area q

def testExtra (m : ExactModel) (c : Carrier) (i : Nat) : Bool :=
  let row:=m.extra.getD i ((0,0,0),#[])
  let s:=row.1
  let ws:=row.2
  decide (s.1<s.2.1 ∧ s.2.1<s.2.2 ∧ s.2.2<10 ∧ ws.size=c.sites) &&
    (List.range c.sites).all (fun w=>dividesWith m.relation (residual m c s (10+i) w) (ws.getD w []))

def checked (m : ExactModel) (c : Carrier) (g : Geometry) : Bool :=
  decide (m.extra.size=c.sites-10 ∧ m.flatWitness.map Prod.fst=g.flatTriangles) &&
    testFlat m c && (List.range m.extra.size).all (testExtra m c)

end Erdos132.ResidualCarrierIdentities
