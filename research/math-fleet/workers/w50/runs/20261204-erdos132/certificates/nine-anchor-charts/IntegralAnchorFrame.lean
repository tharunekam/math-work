import IntegralAnchor

namespace Erdos132.IntegralAnchor

def pin (d : Datum) (i : Nat) : Point := d.sites.getD i default

def independent (d : Datum) (t : Pins) : Bool :=
  let a := pin d t.1
  let u := pointMinus (pin d t.2.1) a
  let v := pointMinus (pin d t.2.2) a
  !(multiply d u.1 v.2 == multiply d u.2 v.1)

def centered (d : Datum) (t : Pins) (p : Point) : Bool :=
  let v := distance d p (pin d t.1)
  v == distance d p (pin d t.2.1) && v == distance d p (pin d t.2.2)

def differences (d : Datum) (t : Pins) (p : Point) : Coeff × Coeff :=
  let v := distance d p (pin d t.1)
  (minus v (distance d p (pin d t.2.1)),minus v (distance d p (pin d t.2.2)))

def checkColumns (d : Datum) (c : Chart) : Bool :=
  independent d c.pins && centered d c.pins c.center &&
  (List.range d.lengths.length).all fun i =>
    let z := d.lengths.getD i default
    differences d c.pins (pointPlus c.center (c.left.getD i default)) == (z,(0,0)) &&
    differences d c.pins (pointPlus c.center (c.right.getD i default)) == ((0,0),z)

def triList : List Pins :=
  (List.range 9).flatMap fun i => (List.range 9).flatMap fun j =>
    ((List.range 9).filter fun h => i<j && j<h).map fun h => (i,j,h)

def containsPins (m : Nat) (t : Pins) : Bool :=
  m.testBit t.1 && m.testBit t.2.1 && m.testBit t.2.2

def Datum.circles (d : Datum) : Bool :=
  (d.centers.all fun c => centered d c.1 c.2) &&
  (triList.all fun t => !independent d t || d.centers.any (fun c => c.1 == t))

def Datum.anchors (d : Datum) : Bool :=
  (d.charts.all fun c => checkColumns d c) &&
  (List.range 512).all fun m =>
    ((List.range 9).countP m.testBit < 9 - 2*(7-d.lengths.length) + 1) ||
    d.charts.any (fun c => containsPins m c.pins)

def Datum.oldEdges (d : Datum) : Bool :=
  d.sites.length == 9 && (d.lengths.length==5 || d.lengths.length==6) &&
  ((List.range 9).all fun i => (List.range 9).all fun j =>
    if i<j then
      let pos := i*(17-i)/2+(j-i-1)
      let label := (d.word >>> (3*pos))%8
      d.lengths[label]? == some (distance d (pin d i) (pin d j))
    else true)

def Datum.frame (d : Datum) : Bool := d.oldEdges && d.circles && d.anchors

end Erdos132.IntegralAnchor
