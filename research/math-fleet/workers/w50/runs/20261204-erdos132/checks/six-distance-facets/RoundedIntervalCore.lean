import Init.Data.Nat.Sqrt
import RealRootCoverCore

namespace Erdos132.RoundedInterval

abbrev I := Int × Int

structure Box where
  bounds : I
  ok : Bool

def whole (l u : Int) : Box := ⟨(l,u),decide (l≤u)⟩
def zero : Box := whole 0 0
def one (D : Int) : Box := whole D D
def lower (p : Box) : Int := p.bounds.1
def upper (p : Box) : Int := p.bounds.2
def ceiling (a b : Int) : Int := -((-a)/b)

def add (a b : Box) : Box :=
  ⟨(lower a+lower b,upper a+upper b),a.ok && b.ok⟩

def sub (a b : Box) : Box :=
  ⟨(lower a-upper b,upper a-lower b),a.ok && b.ok⟩

def half (a : Box) : Box :=
  let l := lower a / 2
  let u := ceiling (upper a) 2
  ⟨(l,u),a.ok && decide (2*l≤lower a ∧ upper a≤2*u)⟩

def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

def mul (D : Int) (a b : Box) : Box :=
  let ll:=lower a*lower b
  let lu:=lower a*upper b
  let ul:=upper a*lower b
  let uu:=upper a*upper b
  let l:=min4 ll lu ul uu / D
  let u:=ceiling (max4 ll lu ul uu) D
  ⟨(l,u),(a.ok && b.ok) && decide
    (D*l≤ll ∧ D*l≤lu ∧ D*l≤ul ∧ D*l≤uu ∧
     ll≤D*u ∧ lu≤D*u ∧ ul≤D*u ∧ uu≤D*u)⟩

def sq (D : Int) (a : Box) : Box :=
  let l0:=lower a
  let u0:=upper a
  let l:=if l0≤0 ∧ 0≤u0 then 0 else (min (l0*l0) (u0*u0))/D
  let u:=ceiling (max (l0*l0) (u0*u0)) D
  ⟨(l,u),a.ok && decide
    ((if 0≤l0 then D*l≤l0*l0 else if u0≤0 then D*l≤u0*u0 else l≤0) ∧
     l0*l0≤D*u ∧ u0*u0≤D*u)⟩

def divPos (D : Int) (a b : Box) : Box :=
  let x:=D*lower a
  let y:=D*upper a
  let v:=lower b
  let w:=upper b
  let l:=min4 (x/v) (x/w) (y/v) (y/w)
  let u:=max4 (ceiling x v) (ceiling x w) (ceiling y v) (ceiling y w)
  ⟨(l,u),(a.ok && b.ok) && decide
    (0<v ∧ l*v≤x ∧ l*w≤x ∧ y≤u*v ∧ y≤u*w)⟩

def root (D : Int) (a : Box) : Box :=
  let l : Int := (Int.toNat (max 0 (lower a)*D)).sqrt
  let u : Int := (Int.toNat (max 0 (upper a)*D)).sqrt+1
  ⟨(l,u),a.ok && decide
    (0≤l ∧ (l=0 ∨ l*l≤D*lower a) ∧ 0≤u ∧ D*upper a≤u*u)⟩

def symmetricRoot (D : Int) (a : Box) : Box :=
  let b:=root D a
  ⟨(-upper b,upper b),b.ok⟩

def disjoint (a b : Box) : Bool :=
  decide (upper a < lower b ∨ upper b < lower a)

def nearCenter (D denom tolerance center : Int) (a : Box) : Bool :=
  decide ((center-tolerance)*D ≤ lower a*denom ∧ upper a*denom ≤ (center+tolerance)*D)

end Erdos132.RoundedInterval
