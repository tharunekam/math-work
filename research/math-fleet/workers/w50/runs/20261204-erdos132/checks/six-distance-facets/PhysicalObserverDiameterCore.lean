import PhysicalObserverSeedCore

namespace Erdos132.ObserverDiameter
open Erdos132.RoundedInterval
open Erdos132.ObserverPatterns (Model Triple site determinant)
open Erdos132.ObserverInterval (stride metric cramer outsideZero PointBox)

structure Witness where
  triple : Triple
  shorter : Nat
  target : Nat × Nat
  old : Bool

def center (M : Model) (w : Witness) : PointBox :=
  cramer stride (site M w.triple.1) (site M w.triple.2.1) (site M w.triple.2.2) zero zero zero

def lowSpoke (M : Model) (w : Witness) : Box :=
  metric stride (center M w) (site M w.shorter)

def comparator (M : Model) (w : Witness) : Box :=
  if w.old then metric stride (site M w.target.1) (site M w.target.2)
  else metric stride (center M w) (site M w.target.1)

def checked (M : Model) (w : Witness) : Bool :=
  let t:=w.triple
  let e:=determinant M t
  let p:=center M w
  let x:=lowSpoke M w
  let y:=comparator M w
  decide (t.1<7 ∧ t.2.1<7 ∧ t.2.2<7 ∧ w.shorter<7 ∧ w.target.1<7 ∧ w.target.2<7 ∧
    e.ok=true ∧ outsideZero e=true ∧ p.1.ok=true ∧ p.2.ok=true ∧ x.ok=true ∧ y.ok=true ∧ upper x<lower y)

end Erdos132.ObserverDiameter
