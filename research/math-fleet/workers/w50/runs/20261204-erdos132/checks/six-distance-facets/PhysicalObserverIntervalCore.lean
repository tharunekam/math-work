import RoundedIntervalCore

namespace Erdos132.ObserverInterval
open Erdos132.RoundedInterval

abbrev PointBox := Box × Box

def stride : Int := 10000000000000000000000

def scaledCenter (c : Int) : Box :=
  whole ((c-3)*1000000000000) ((c+3)*1000000000000)

def pin (p : Int × Int) : PointBox := (scaledCenter p.1,scaledCenter p.2)

def times (n : Nat) (a : Box) : Box :=
  ⟨((n:Int)*lower a,(n:Int)*upper a),a.ok⟩

def neg (a : Box) : Box := ⟨(-upper a,-lower a),a.ok⟩

def divided (D : Int) (a b : Box) : Box :=
  if upper b<0 then divPos D (neg a) (neg b) else divPos D a b

def norm (D : Int) (z : PointBox) : Box := add (sq D z.1) (sq D z.2)

def difference (p q : PointBox) : PointBox := (sub p.1 q.1,sub p.2 q.2)

def metric (D : Int) (p q : PointBox) : Box := norm D (difference p q)

def det (D : Int) (a b c : PointBox) : Box :=
  sub (mul D (times 2 (sub b.1 a.1)) (times 2 (sub c.2 a.2)))
      (mul D (times 2 (sub b.2 a.2)) (times 2 (sub c.1 a.1)))

def rhs (D : Int) (a b : PointBox) (ra rb : Box) : Box :=
  add (sub (norm D b) (norm D a)) (sub ra rb)

def cramer (D : Int) (a b c : PointBox) (ra rb rc : Box) : PointBox :=
  let e:=det D a b c
  let u:=rhs D a b ra rb
  let v:=rhs D a c ra rc
  (divided D (sub (mul D u (times 2 (sub c.2 a.2)))
                    (mul D (times 2 (sub b.2 a.2)) v)) e,
   divided D (sub (mul D (times 2 (sub b.1 a.1)) v)
                    (mul D (times 2 (sub c.1 a.1)) u)) e)

def outsideZero (a : Box) : Bool := decide (upper a<0 ∨ 0<lower a)

def brackets (a b : Box) : Box :=
  whole (max (lower a) (lower b)) (min (upper a) (upper b))

def excludesCommonCircle (D : Int) (a b c : PointBox) (radius : Box) : Bool :=
  let sides:=mul D (mul D (metric D a b) (metric D a c)) (metric D b c)
  let area:=mul D (sq D (det D a b c)) radius
  sides.ok && area.ok && decide (upper area < 4*lower sides)

end Erdos132.ObserverInterval
